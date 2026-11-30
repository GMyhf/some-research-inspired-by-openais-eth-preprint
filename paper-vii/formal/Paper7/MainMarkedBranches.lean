import Paper7.MainSparseTree
import Paper7.MainLiteralMarks
import Paper7.GadgetTabulation

/-! Original structural branches use the fixed ordinary bit sets. Their
literal factors, neutral unused bits and disjoint sparsification identity
hold before any scalar specialization. -/

namespace Paper7.MainMarkedBranches
open scoped BigOperators
variable {V R : Type} [Fintype V] [DecidableEq V] [CommSemiring R]

def splice (S : Finset V) (a : S→Bool) (b : {v // v∉S}→Bool) (v : V) : Bool :=
  if h:v∈S then a ⟨v,h⟩ else b ⟨v,h⟩

omit [Fintype V] in
@[simp] theorem splice_fixed (S : Finset V) (a : S→Bool) (b : {v // v∉S}→Bool) (v : S) :
    splice S a b v.val=a v := dif_pos v.property

omit [Fintype V] in
@[simp] theorem splice_free (S : Finset V) (a : S→Bool) (b : {v // v∉S}→Bool) (v : {v // v∉S}) :
    splice S a b v.val=b v := dif_neg v.property

def assignments (S : Finset V) : (V→Bool) ≃ ((S→Bool) × ({v // v∉S}→Bool)) where
  toFun z := (fun v=>z v.val,fun v=>z v.val)
  invFun ab := splice S ab.1 ab.2
  left_inv z := by funext v;dsimp [splice];split <;>rfl
  right_inv ab := by
    apply Prod.ext
    · funext v;exact splice_fixed S ab.1 ab.2 v
    · funext v;exact splice_free S ab.1 ab.2 v

theorem branch (S : Finset V) (U : V→Bool→R) (c : (V→Bool)→R) :
    (∑z,(∏v,U v (z v))*c z)=
      ∑a:S→Bool,(∏v:S,U v.val (a v))*
        ∑b:{v // v∉S}→Bool,(∏v:{v // v∉S},U v.val (b v))*c (splice S a b) := by
  classical
  rw [←(assignments S).symm.sum_comp (fun z => (∏v,U v (z v))*c z),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (∏v,U v (splice S a b v))*c (splice S a b)=_
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun v=>v∈S) (fun v=>U v (splice S a b v))]
  simp only [splice_fixed,splice_free,mul_assoc]
  rw [Subsingleton.elim (Subtype.fintype (fun v : V => v∈S)) (Finset.Subtype.fintype S)]

def marked (M : Finset V) (U : V→Bool→R) (v : V) (b : Bool) : R :=
  if v∈M then U v b else 1

theorem marked_branch (M S : Finset V) (U : V→Bool→R) (c : (V→Bool)→R) :
    (∑z,(∏v,marked M U v (z v))*c z)=
      ∑a:S→Bool,(∏v:S,if v.val∈M then U v.val (a v) else 1)*
        ∑b:{v // v∉S}→Bool,(∏v:{v // v∉S},if v.val∈M then U v.val (b v) else 1)*
          c (splice S a b) := branch S (marked M U) c

theorem neutral (U : V→Bool→R) :
    (∑z:V→Bool,∏v,U v (z v))=∏v,(U v false+U v true) := by
  rw [←Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [Fintype.sum_bool]
  exact add_comm _ _

theorem unused (U : V→Bool→R) (c : R) :
    (∑z:V→Bool,(∏v,U v (z v))*c)=(∏v,(U v false+U v true))*c := by
  rw [←Finset.sum_mul,neutral]

theorem failed (U : V→Bool→R) (c : (V→Bool)→R) (zero : ∀z,c z=0) :
    (∑z,(∏v,U v (z v))*c z)=0 := by simp only [zero,mul_zero,Finset.sum_const_zero]

/-- This is the actual source tree built from the unweighted clause set;
the build function has no argument for U or for any scalar weight bits. -/
theorem source_sparsification (M : Finset V) (U : V→Bool→R)
    (threshold fuel : ℕ) (F : MainSparse.Form V) :
    ((MainSparse.build threshold fuel F).leaves.map (fun G =>
      MainSparse.weight G (fun z => ∏v,marked M U v (z v)))).sum=
      MainSparse.weight F (fun z => ∏v,marked M U v (z v)) :=
  MainSparse.weighted_tree threshold fuel F _

end Paper7.MainMarkedBranches
#print axioms Paper7.MainMarkedBranches.marked_branch
#print axioms Paper7.MainMarkedBranches.unused
#print axioms Paper7.MainMarkedBranches.source_sparsification
