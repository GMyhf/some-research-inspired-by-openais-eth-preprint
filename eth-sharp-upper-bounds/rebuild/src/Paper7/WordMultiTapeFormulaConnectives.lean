import Paper7.WordMultiTapeFormulaTemplate
import Paper7.WordMultiTapeWindow

/-! Boolean operations, bounded tape searches and an arbitrary fixed
finite machine transition table become actual low fan-in expressions. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree.Formula
open CounterCode.Stmt.Emitter DNNF.OrdinaryFile.Writer

def value (f : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool):=(f.tree v).value m
def safe (f : Formula k) (v : Fin k→ℕ) (t : ℕ):=(f.tree v).above t
def binary (f : Bool→Bool→Bool) (a b : Formula k):=Formula.op (Flat.mask f) a b
def allOf (xs : List (Formula k)):=xs.foldr (binary (· && ·)) (.fixed true)
def oneOf (xs : List (Formula k)):=xs.foldr (binary (· || ·)) (.fixed false)
def same (b : Bool) (a : Formula k):=if b then a else binary (fun x _=>!x) a (.fixed false)
def choose (key yes no : Formula k):=binary (· || ·) (binary (· && ·) key yes) (binary (fun x y=>!x && y) key no)

theorem binary_value (f : Bool→Bool→Bool) (a b : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (binary f a b).value v m=f (a.value v m) (b.value v m):=by simp [binary,value,tree,Expr.value,Flat.mask_value]
theorem all_value (xs : List (Formula k)) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (allOf xs).value v m=xs.all (fun f=>f.value v m):=by
  induction xs with | nil=>rfl | cons x xs ih=>change (binary _ x (allOf xs)).value v m=_;rw [binary_value,ih];rfl
theorem one_value (xs : List (Formula k)) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (oneOf xs).value v m=xs.any (fun f=>f.value v m):=by
  induction xs with | nil=>rfl | cons x xs ih=>change (binary _ x (oneOf xs)).value v m=_;rw [binary_value,ih];rfl
theorem same_value (b : Bool) (a : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (same b a).value v m=decide (a.value v m=b):=by cases b <;> simp [same,binary_value]
theorem choose_value (a b c : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (choose a b c).value v m=(if a.value v m then b.value v m else c.value v m):=by
  simp only [choose,binary_value];cases a.value v m <;> simp

theorem any_value (n : Term k) (body : Formula (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (Formula.any n body).value v m=(List.range (n.eval v)).any (fun j=>body.value (extend v j) m):=by
  simp [value,tree,fold_value,Expr.value,Function.comp_def]

theorem any_safe (n : Term k) (body : Formula (k+1)) (v : Fin k→ℕ) (t : ℕ) :
    (Formula.any n body).safe v t ↔ ∀j<n.eval v,body.safe (extend v j) t:=by
  simp [safe,tree,fold_above,Expr.above]

theorem all_safe (xs : List (Formula k)) (v : Fin k→ℕ) (t : ℕ) :
    (allOf xs).safe v t ↔ ∀f∈xs,f.safe v t:=by
  induction xs with | nil=>simp [allOf,safe,tree,Expr.above] | cons x xs ih=>change (x.safe v t ∧ (allOf xs).safe v t) ↔ _;simp [ih]
theorem one_safe (xs : List (Formula k)) (v : Fin k→ℕ) (t : ℕ) :
    (oneOf xs).safe v t ↔ ∀f∈xs,f.safe v t:=by
  induction xs with | nil=>simp [oneOf,safe,tree,Expr.above] | cons x xs ih=>change (x.safe v t ∧ (oneOf xs).safe v t) ↔ _;simp [ih]

def rowTest (inputs : Fin q→Formula k) (bits : Fin q→Bool):=
  allOf ((List.finRange q).map (fun i=>same (bits i) (inputs i)))
def lookup (inputs : Query q h B→Formula k) (M : Machine q h B) (a : Answer q h B):=
  oneOf (((List.finRange (2^(q+h*B))).filter (fun row=>actionBits (result M row) a)).map
    (fun j=>rowTest (inputs ∘ (queryCode q h B).symm) (decodeKey j ∘ (queryCode q h B).symm)))

theorem row_test (inputs : Fin q→Formula k) (bits : Fin q→Bool) (v : Fin k→ℕ) (m : ℤ→Bool):
    (rowTest inputs bits).value v m=true ↔ ∀i,(inputs i).value v m=bits i:=by
  simp [rowTest,all_value,List.all_eq_true,same_value]

theorem code_decode (r : Fin (2^(q+h*B))) : code (decodeKey (q:=q) (k:=h) (B:=B) r)=r:=by
  apply valueBits_inj _
  funext i
  have digit : valueBits (code (decodeKey (q:=q) (k:=h) (B:=B) r)) i=decodeKey r ((queryCode q h B).symm i):=bitWord_digit _ i
  simpa only [decodeKey,Equiv.apply_symm_apply] using digit

theorem lookup_eval (inputs : Query q h B→Formula k) (M : Machine q h B) (a : Answer q h B) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (lookup inputs M a).value v m=actionBits (result M (code (fun j=>(inputs j).value v m))) a:=by
  let qry:=fun j=>(inputs j).value v m
  apply Bool.eq_iff_iff.mpr
  simp only [lookup,one_value,List.any_eq_true,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  constructor
  · rintro ⟨_,⟨j,active,rfl⟩,good⟩
    have bits:qry=decodeKey j:=by
      funext z;simpa [qry] using (row_test _ _ _ _).mp good ((queryCode q h B) z)
    change actionBits (result M (code qry)) a=true;rw [bits,code_decode];exact active
  · intro active
    refine ⟨_,⟨code qry,active,rfl⟩,?_⟩
    apply (row_test _ _ _ _).2;intro j;simp only [Function.comp_apply,decode_code];rfl

theorem lookup_safe (inputs : Query q h B→Formula k) (M : Machine q h B) (a : Answer q h B) (v : Fin k→ℕ) (t : ℕ)
    (all_ : ∀i,(inputs i).safe v t) : (lookup inputs M a).safe v t:=by
  apply (one_safe ..).2;intro f h;rcases List.mem_map.mp h with ⟨j,_,rfl⟩
  apply (all_safe ..).2;intro f h;rcases List.mem_map.mp h with ⟨i,_,rfl⟩
  unfold same;split
  · exact all_ _
  · exact ⟨all_ _,trivial⟩

end Paper7.WordSimulation.MultiTape.BooleanTree.Formula
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Formula.lookup_eval
