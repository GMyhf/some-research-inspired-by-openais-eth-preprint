import Paper7.WordMultiTapeProducers
import Paper7.FinitePrecisionStreamLists

/-! A sequential bit-address store for generating witnesses. A lookup
compares real variable names, walks past the stored name and data field,
and returns the query head to its start. There is no constant-cost random
access to the assignment. -/
namespace Paper7.WordSimulation.MultiTape.Rules.Store
open BitStream
variable {X : Type} [DecidableEq X]

abbrev Book := List (Tape×Bool)

def walk : Tape→ℕ
  | []=>1 | _::xs=>1+walk xs

theorem walk_cost (xs : Tape) : walk xs=xs.length+1 := by induction xs <;> simp_all [walk]; omega

def compare : Tape→Tape→Bool×ℕ
  | [],[] => (true,2)
  | [],_::_ | _::_,[] => (false,2)
  | b::xs,c::ys =>
    let tail := compare xs ys
    ((b==c) && tail.1,tail.2+3)

theorem compare_value (xs ys : Tape) : (compare xs ys).1=decide (xs=ys) := by
  induction xs generalizing ys with
  | nil=>cases ys <;> rfl
  | cons x xs ih=>cases ys with | nil=>rfl | cons y ys=>cases x <;> cases y <;> simp [compare,ih]

theorem compare_cost (xs ys : Tape) : (compare xs ys).2≤3*xs.length+2 := by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp [compare]
  | cons x xs ih=>cases ys with
    | nil=>simp [compare]
    | cons y ys=>simp only [compare,List.length_cons,Nat.mul_succ];have z:=ih ys;omega

def search (key : Tape) : Book→Option Bool×ℕ
  | []=>(none,1)
  | (word,b)::rs=>
    let test := compare key word
    let here := test.2+walk key+walk word+3
    if test.1 then (some b,here) else let tail:=search key rs; (tail.1,here+tail.2)

def contents (c : Codec X) (s : Book) : Contents X := fun i=>(search (c.bits i) s).1

def Limited (s : Book) (A : ℕ) := ∀e∈s,e.1.length≤A

theorem search_cost (key : Tape) (s : Book) (A : ℕ) (kw : key.length≤A) (words : Limited s A) :
    (search key s).2≤s.length*(5*A+7)+1 := by
  induction s with
  | nil=>simp [search]
  | cons e rs ih=>
    obtain ⟨word,b⟩:=e
    have head:=words (word,b) List.mem_cons_self
    change word.length≤A at head
    have tail:=ih (fun j h=>words j (List.mem_cons_of_mem _ h))
    have cmp:=compare_cost key word
    simp only [search,walk_cost,List.length_cons]
    rw [Nat.succ_mul rs.length]
    split <;> omega

omit [DecidableEq X] in
theorem codecs_inj (c : Codec X) : Function.Injective c.bits := by
  intro a b eq
  have same:=congrArg c.parse eq
  simpa only [c.parse_bits,Option.some.injEq,Prod.mk.injEq,and_true] using same

theorem add_value (c : Codec X) (s : Book) (i : X) (b : Bool) :
    contents c ((c.bits i,b)::s)=Function.update (contents c s) i (some b) := by
  funext j
  by_cases e : j=i <;> simp [contents,search,compare_value,(codecs_inj c).eq_iff,Function.update_apply,e]

def conditions (c : Codec X) (s : Book) : List (DefinitionalCNF.Literal X)→Bool×ℕ
  | []=>(true,1)
  | (j,b)::ls=>
    let R:=search (c.bits j) s
    let rest:=conditions c s ls
    (decide (R.1=some b) && rest.1,R.2+walk (c.bits j)+rest.2+3)

omit [DecidableEq X] in
theorem conditions_value (c : Codec X) (s : Book) (ls : List (DefinitionalCNF.Literal X)) :
    (conditions c s ls).1=ls.all (fun l=>contents c s l.1=some l.2) := by
  induction ls with | nil=>rfl | cons l ls ih=>cases l;simp [conditions,contents,ih]

omit [DecidableEq X] in
theorem conditions_cost (c : Codec X) (s : Book) (ls : List (DefinitionalCNF.Literal X)) (A L : ℕ)
    (bits : ∀i,(c.bits i).length≤A) (bound : Limited s A) (len : s.length≤L) :
    (conditions c s ls).2≤ls.length*(L*(5*A+7)+A+5)+1 := by
  induction ls with
  | nil=>simp [conditions]
  | cons l ls ih=>
    obtain ⟨j,b⟩:=l
    have old:=(search_cost (c.bits j) s A (bits j) bound).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
    have key:=bits j
    simp only [conditions,walk_cost,List.length_cons]
    rw [Nat.succ_mul ls.length]
    omega

def sourceBit (c : Codec X) (s : Book) : Source X→Option Bool×ℕ
  | .inr b=>(some b,1)
  | .inl i=>let R:=search (c.bits i) s; (R.1,R.2+walk (c.bits i))

omit [DecidableEq X] in
theorem source_value (c : Codec X) (s : Book) (x : Source X) : (sourceBit c s x).1=readSource (contents c s) x := by cases x <;> rfl

omit [DecidableEq X] in
theorem source_cost (c : Codec X) (s : Book) (x : Source X) (A L : ℕ)
    (bits : ∀i,(c.bits i).length≤A) (bound : Limited s A) (len : s.length≤L) :
    (sourceBit c s x).2≤L*(5*A+7)+A+2 := by
  cases x with
  | inr b=>simp [sourceBit]
  | inl i=>
    have old:=(search_cost (c.bits i) s A (bits i) bound).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
    have key:=bits i
    simp only [sourceBit,walk_cost]
    omega

def post (c : Codec X) (r : Rule X) (s : Book) : Book×ℕ :=
  let on_ := conditions c s r.guards
  let src := sourceBit c s r.source
  let v := if on_.1 then src.1 else none
  let price := on_.2+src.2+1
  match v with
  | none=>(s,price)
  | some b=>((c.bits r.target,b)::s,price+walk (c.bits r.target)+2)

theorem post_value (c : Codec X) (s : Book) (r : Rule X) : contents c (post c r s).1=writeRule (contents c s) r := by
  unfold post writeRule ready
  simp only [conditions_value,source_value]
  split <;> rename_i eq <;> simp [eq,add_value]

def postPrice (A L U : ℕ) := U*(L*(5*A+7)+A+5)+1+(L*(5*A+7)+A+2)+A+4

omit [DecidableEq X] in
theorem post_cost (c : Codec X) (s : Book) (r : Rule X) (A L U : ℕ) (bits : ∀i,(c.bits i).length≤A)
    (bound : Limited s A) (len : s.length≤L) (width : r.guards.length≤U) :
    let out:=post c r s
    Limited out.1 A ∧ out.1.length≤s.length+1 ∧ out.2≤postPrice A L U := by
  have cs:=(conditions_cost c s r.guards A L bits bound len).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ width) _)
  have src:=source_cost c s r.source A L bits bound len
  have dest:=bits r.target
  simp only [post,postPrice,walk_cost]
  split
  · exact ⟨bound,Nat.le_succ _,by dsimp only;omega⟩
  · refine ⟨?_,le_rfl,by dsimp only;omega⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|tail
    · exact dest
    · exact bound e tail

end Paper7.WordSimulation.MultiTape.Rules.Store
#print axioms Paper7.WordSimulation.MultiTape.Rules.Store.post_value
#print axioms Paper7.WordSimulation.MultiTape.Rules.Store.post_cost
