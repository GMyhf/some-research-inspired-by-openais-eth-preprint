import Paper7.BackdoorCountFree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Executable streaming branch counts and leaf-dependent ranks. The
successful bounded three-way backdoor search feeds the same original
equations to every quadratic leaf. -/

namespace Paper7.QuadraticVerifier.BackdoorCount
open RankReduction
open scoped BigOperators

def accepted (L : Input n r) : Finset (X n) :=
  Finset.univ.filter (fun x => ∀ j, sparseEval (L j) x=0)

theorem mem_accepted (L : Input n r) (x : X n) : x∈accepted L ↔ satisfies L x := by simp [accepted,satisfies]

def fiber (L : Input n r) (B z : Support n) := (accepted L).filter (fun x => ones x ∩ B=z)

def branchEquiv (L : Input n r) (B z : Support n) (hz : z⊆B)
    (small : ∀j U,U∈L j→(U\B).card≤2) :
    ↥(zeroSet (compactRows L B z)) ≃ ↥(fiber L B z) where
  toFun y := ⟨merge B z y.val,by
    have f := merge_fixed B z hz y.val
    refine Finset.mem_filter.mpr ⟨(mem_accepted ..).mpr ((compact_correct L B z small _ f).mp ?_),f⟩
    rw [gather_merge]
    exact (mem_zeroSet ..).mp y.property⟩
  invFun x := ⟨gather B x.val,by
    obtain ⟨a,f⟩ := Finset.mem_filter.mp x.property
    exact (mem_zeroSet ..).mpr ((compact_correct L B z small _ f).mpr ((mem_accepted ..).mp a))⟩
  left_inv y := Subtype.ext (gather_merge B z y.val)
  right_inv x := Subtype.ext (merge_gather B z x.val (Finset.mem_filter.mp x.property).2)

def leaf (L : Input n r) (B z : Support n) := reduce Bᶜ.card (compactRows L B z)

theorem leaf_exact (L : Input n r) (B z : Support n) (hz : z⊆B)
    (small : ∀j U,U∈L j→(U\B).card≤2) : (leaf L B z).streamValue=(fiber L B z).card := by
  have eq := Fintype.card_congr (branchEquiv L B z hz small)
  simp only [Fintype.card_coe] at eq
  rw [leaf,stream_correct,eq]

def visit {M : Type*} [Add M] : List (Fin n) → (Support n → M) → M
  | [],f => f ∅
  | i::tail,f => visit tail f + visit tail (fun z => f (insert i z))

theorem visit_eq {M : Type*} [AddCommMonoid M] (ids : List (Fin n)) (nd : ids.Nodup)
    (f : Support n → M) : visit ids f=∑ z∈ids.toFinset.powerset,f z := by
  induction ids generalizing f with
  | nil => simp [visit]
  | cons i ids ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [visit,List.toFinset_cons,Finset.sum_powerset_insert (by simpa using fresh),ih tail,ih tail]

def count (L : Input n r) (B : Support n) := visit (B.sort (·≤·)) (fun z => (leaf L B z).streamValue)
def masks (L : Input n r) (B : Support n) := visit (B.sort (·≤·)) (fun z => (leaf L B z).masks)
def innerCells (L : Input n r) (B : Support n) := visit (B.sort (·≤·)) (fun z => (leaf L B z).innerCells)

theorem count_exact (L : Input n r) (B : Support n) (small : ∀j U,U∈L j→(U\B).card≤2) :
    count L B=(accepted L).card := by
  rw [count,visit_eq _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
  have cover : (accepted L : Set (X n)).MapsTo (fun x => ones x∩B) (↑B.powerset : Set (Support n)) :=
    fun x _ => Finset.mem_powerset.mpr Finset.inter_subset_right
  have sum : ∑ z∈B.powerset,(fiber L B z).card=(accepted L).card := (Finset.card_eq_sum_card_fiberwise cover).symm
  rw [←sum,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun z hz => leaf_exact L B z (Finset.mem_powerset.mp hz) small)

theorem total_masks (L : Input n r) (B : Support n) :
    masks L B=∑ z∈B.powerset,(leaf L B z).masks := by rw [masks,visit_eq _ (Finset.sort_nodup _ _),Finset.sort_toFinset]

theorem leaves (B : Support n) : visit (B.sort (·≤·)) (fun _ => (1:ℕ))=2^B.card := by
  rw [visit_eq _ (Finset.sort_nodup _ _),Finset.sort_toFinset]; simp

theorem inner_work (L : Input n r) (B : Support n) :
    innerCells L B ≤ masks L B*(12*(n+1)^3) := by
  rw [total_masks,innerCells,visit_eq _ (Finset.sort_nodup _ _),Finset.sort_toFinset,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z _
  have d : Bᶜ.card≤n := by simpa using Finset.card_le_univ Bᶜ
  exact (leaf L B z).inner_bound.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ d) 3)))

def supports (L : Input n r) (j : Fin r) := (L j).toFinset

def find (L : Input n r) (permitted : Support n) (b : ℕ) :=
  Backdoor.search permitted b (Backdoor.edgeList (supports L))

def searchCount (L : Input n r) (permitted : Support n) (b : ℕ) :=
  (find L permitted b).answer.map (count L)

theorem picked (L : Input n r) (permitted : Support n) (b : ℕ) (B : Support n)
    (got : (find L permitted b).answer=some B) :
    B ⊆ permitted ∧ B.card≤b ∧ ∀j U,U∈L j → (U\B).card≤2 := by
  obtain ⟨inside,size,valid⟩ := Backdoor.sound permitted b _ B got
  have all := (Backdoor.hit_iff _ _).mp ((Backdoor.edge_hit _ _).mp valid)
  refine ⟨inside,size,?_⟩
  intro j U hu
  exact all U (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr hu⟩)

theorem search_correct (L : Input n r) (permitted : Support n) (b : ℕ) :
    ((searchCount L permitted b).isSome ↔ ∃ B⊆permitted,B.card≤b ∧
      ∀ j z,z⊆B → NormalBarrier.degreeAtMost 2 (Backdoor.branch (Backdoor.coeff (supports L) j) B z)) ∧
    (∀ v, searchCount L permitted b=some v → v=(accepted L).card) ∧
    (find L permitted b).visits≤Backdoor.treeBudget b := by
  have facts := Backdoor.search_explicit (supports L) permitted b
  refine ⟨by simpa [searchCount,find] using facts.1,?_,facts.2⟩
  intro v hv
  obtain ⟨B,hb,rfl⟩ := Option.map_eq_some_iff.mp hv
  exact count_exact L B (picked L permitted b B hb).2.2

end Paper7.QuadraticVerifier.BackdoorCount

#print axioms Paper7.QuadraticVerifier.BackdoorCount.search_correct
#print axioms Paper7.QuadraticVerifier.BackdoorCount.leaf_exact
#print axioms Paper7.QuadraticVerifier.BackdoorCount.inner_work
