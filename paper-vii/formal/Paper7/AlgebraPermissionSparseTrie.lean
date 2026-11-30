import Paper7.FinitePrecisionSparseBounds

/-! A common truncated radix trie around a finite ordered set of marked
sample nodes. It depends only on these nodes and their digits. Every leaf
either has the full requested depth or contains no marked sample. -/
namespace Paper7.SparseTrie
open Finset
variable {S D:Type} [Fintype D] [DecidableEq D] (digits:S→ℕ→D)

def section_ (T:Finset S) (l:ℕ) (d:D):Finset S:=T.filter (fun s=>digits s l=d)

def leaves : ℕ→ℕ→Finset S→Finset (List D)
  | 0,_,_=>{[]}
  | a+1,l,T=>if T.Nonempty then univ.biUnion (fun d:D=>(leaves a (l+1) (section_ digits T l d)).image (d::·)) else {[]}

def route : ℕ→ℕ→Finset S→S→List D
  | 0,_,_,_=>[]
  | a+1,l,T,s=>if T.Nonempty then (digits s l)::route a (l+1) (section_ digits T l (digits s l)) s else []

theorem visit (a l:ℕ) (T:Finset S) (s:S):route digits a l T s∈leaves digits a l T:=by
  induction a generalizing l T with
  | zero => simp [route,leaves]
  | succ a ih =>
    by_cases h:T.Nonempty
    · simp only [route,leaves,if_pos h,mem_biUnion,mem_univ,true_and]
      exact ⟨digits s l,mem_image_of_mem _ (ih _ _)⟩
    · simp [route,leaves,h]

omit [Fintype D] in
theorem depth (a l:ℕ) (T:Finset S) (s:S):(route digits a l T s).length≤a:=by
  induction a generalizing l T with
  | zero=>simp [route]
  | succ a ih=>by_cases h:T.Nonempty <;> simp [route,h,ih]

/-- Each prefix records the actual successive digits of its addressed row. -/
def Agrees (s:S):ℕ→List D→Prop
  | _,[]=>True
  | l,d::ds=>digits s l=d ∧ Agrees s (l+1) ds

omit [Fintype D] in
theorem agrees (a l:ℕ) (T:Finset S) (s:S):Agrees digits s l (route digits a l T s):=by
  induction a generalizing l T with
  | zero=>simp [Agrees,route]
  | succ a ih=>by_cases h:T.Nonempty <;> simp [Agrees,route,h,ih]

omit [Fintype D] in
theorem marked (a l:ℕ) (T:Finset S) (s b:S) (hb:b∈T)
    (shared:Agrees digits b l (route digits a l T s)):(route digits a l T s).length=a:=by
  induction a generalizing l T with
  | zero=>rfl
  | succ a ih=>
    have non:T.Nonempty:=⟨b,hb⟩
    simp only [route,if_pos non,Agrees] at shared ⊢
    exact congrArg Nat.succ (ih _ _ (mem_filter.mpr ⟨hb,shared.1⟩) shared.2)

theorem budget [Nonempty D] (a l:ℕ) (T:Finset S):
    (leaves digits a l T).card≤1+(Fintype.card D-1)*a*T.card:=by
  classical
  induction a generalizing l T with
  | zero=>simp [leaves]
  | succ a ih=>
    by_cases h:T.Nonempty
    · rw [leaves,if_pos h]
      have child:(∑d:D,(section_ digits T l d).card)=T.card:=by
        exact (card_eq_sum_card_fiberwise (s:=T) (t:=univ) (f:=fun s=>digits s l) (fun _ _=>mem_univ _)).symm
      calc
        _≤∑d:D,((leaves digits a (l+1) (section_ digits T l d)).image (d::·)).card:=card_biUnion_le
        _≤∑d:D,(1+(Fintype.card D-1)*a*(section_ digits T l d).card):=
          sum_le_sum (fun d _=>card_image_le.trans (ih _ _))
        _=Fintype.card D+(Fintype.card D-1)*a*T.card:=by
          rw [sum_add_distrib,←mul_sum,child];simp
        _≤1+(Fintype.card D-1)*(a+1)*T.card:=by
          have dpos:0<Fintype.card D:=Fintype.card_pos
          have tpos:=card_pos.mpr h
          have le:=Nat.le_mul_of_pos_right (Fintype.card D-1) tpos
          rw [Nat.mul_succ,add_mul];omega
    · simp [leaves,h]

#print axioms visit
#print axioms marked
#print axioms budget
end Paper7.SparseTrie
