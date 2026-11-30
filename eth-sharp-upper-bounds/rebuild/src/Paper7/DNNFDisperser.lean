import Paper7.DNNFPermutationCount
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An elementary finite disperser from 32 permutations. No existence or
independence assumption for random expanders is used. -/

namespace Paper7.DNNF.Permutations

open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

def Hits (m : ℕ) (f : Fin 32 → Equiv.Perm V) :=
  ∀ A B : Finset V, A.card=m → B.card=m → ∃ i v, v∈A ∧ f i v∈B

theorem exists_hits {m : ℕ} (hm : 0<m) (hn : Fintype.card V=4*m) :
    ∃ f : Fin 32 → Equiv.Perm V, Hits m f := by
  classical
  by_contra none
  let sets := (Finset.univ : Finset V).powersetCard m
  let pairs := sets ×ˢ sets
  let bad (p : Finset V × Finset V) := Fintype.piFinset fun _i : Fin 32 => stays p.1 p.2ᶜ
  let P := Fintype.card (Equiv.Perm V)
  have hpair : pairs.card ≤ 4^(4*m) := by
    calc
      pairs.card ≤ Fintype.card (Finset V × Finset V) := Finset.card_le_univ _
      _ = (2^(4*m))*(2^(4*m)) := by simp [hn,Fintype.card_finset]
      _ = _ := by rw [← mul_pow]; rfl
  have hbad (p) (hp : p∈pairs) : (bad p).card*(4^m)^32 ≤ P^32*(3^m)^32 := by
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hp
    have h := misses_quarter hn p.1 p.2 (Finset.mem_powersetCard.mp hA).2 (Finset.mem_powersetCard.mp hB).2
    simpa [bad,P,mul_pow] using Nat.pow_le_pow_left h 32
  have hall : (Finset.univ : Finset (Fin 32→Equiv.Perm V)) ⊆ pairs.biUnion bad := by
    intro f _
    have h : ¬Hits m f := fun h => none ⟨f,h⟩
    unfold Hits at h
    push_neg at h
    obtain ⟨A,B,hA,hB,avoid⟩ := h
    refine Finset.mem_biUnion.mpr ⟨(A,B),Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hA⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hB⟩⟩,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_compl.mpr (avoid i v hv)
  have total : P^32 ≤ ∑ p∈pairs, (bad p).card := by
    simpa [P] using (Finset.card_le_card hall).trans Finset.card_biUnion_le
  have hsize : P^32*(4^m)^32 ≤ P^32*(4^(4*m)*(3^m)^32) := by
    calc
      _ ≤ (∑ p∈pairs, (bad p).card)*(4^m)^32 := Nat.mul_le_mul_right _ total
      _ = ∑ p∈pairs, (bad p).card*(4^m)^32 := Finset.sum_mul _ _ _
      _ ≤ ∑ _p∈pairs, (P^32*(3^m)^32) := Finset.sum_le_sum hbad
      _ = P^32*(pairs.card*(3^m)^32) := by simp; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpair)
  have hbase : 4^4 * 3^32 < (4:ℕ)^32 := by decide
  have hstrict : 4^(4*m)*(3^m)^32 < (4^m)^32 := by
    simpa only [mul_pow,← pow_mul,Nat.mul_comm 32 m] using Nat.pow_lt_pow_left hbase hm.ne'
  have hP : 0<P := Fintype.card_pos
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left hsize (Nat.pow_pos hP))) hstrict

end Paper7.DNNF.Permutations

#print axioms Paper7.DNNF.Permutations.exists_hits
