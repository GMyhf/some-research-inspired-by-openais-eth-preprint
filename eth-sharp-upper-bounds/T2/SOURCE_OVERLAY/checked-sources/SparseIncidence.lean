import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Exact combinatorial scheduling bounds for the Appendix D sparse query

These lemmas bound the number of degree arrays and high-incidence branches.
They are combinatorial certificates, not a sequential machine implementation.
-/
namespace SharpETH.Compact
open scoped BigOperators

/-- Every legal degree-array lies in a box of (K+1) choices per entry. -/
def DegreeArray (B : Type) [Fintype B] (N : B → ℕ) (K : ℕ) :=
  {a : B → Fin (K+1) // (∀ b, (a b : ℕ) ≤ N b) ∧ ∑ b, (a b : ℕ) ≤ K}

theorem degree_arrays_bound {B : Type} [Fintype B] (N : B → ℕ) (K : ℕ) :
    Nat.card (DegreeArray B N K) ≤ (K+1) ^ Fintype.card B := by
  classical
  have h := Nat.card_le_card_of_injective
    (fun v : DegreeArray B N K => (v.1 : B → Fin (K+1))) Subtype.val_injective
  simpa only [Nat.card_eq_fintype_card (α := B → Fin (K+1)), Fintype.card_fun,
    Fintype.card_fin] using h

/-- Omit the implicit empty blocks by choosing any finite block set. -/
def blockSupport {I B : Type} [DecidableEq B] (bucket : I → B)
    (S : Finset I) (b : B) : Finset I :=
  S.filter (fun i => bucket i = b)

@[simp] theorem mem_blockSupport {I B : Type} [DecidableEq B]
    (bucket : I → B) (S : Finset I) (b : B) (i : I) :
    i ∈ blockSupport bucket S b ↔ i ∈ S ∧ bucket i = b := Finset.mem_filter

theorem blocks_partition {I B : Type} [DecidableEq B] [Fintype B] [DecidableEq I]
    (bucket : I → B) (S : Finset I) :
    Finset.univ.biUnion (blockSupport bucket S) = S := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_blockSupport]
  exact ⟨fun ⟨_,hi,_⟩ => hi, fun hi => ⟨bucket i,hi,rfl⟩⟩

theorem blocks_card_sum {I B : Type} [DecidableEq B] [Fintype B] [DecidableEq I]
    (bucket : I → B) (S : Finset I) :
    (∑ b, (blockSupport bucket S b).card) = S.card := by
  rw [← blocks_partition bucket S,Finset.card_biUnion]
  · simp only [blocks_partition]
  · intro b _ c _ h
    exact Finset.disjoint_left.mpr fun i hi hc =>
      h (((mem_blockSupport ..).mp hi).2.symm.trans ((mem_blockSupport ..).mp hc).2)

/-- Exact uniqueness of assembling a support from valid disjoint block pieces. -/
theorem blocks_of_union {I B : Type} [DecidableEq B] [Fintype B] [DecidableEq I]
    (bucket : I → B) (parts : B → Finset I)
    (legal : ∀ b i, i ∈ parts b → bucket i = b) (b : B) :
    blockSupport bucket (Finset.univ.biUnion parts) b = parts b := by
  ext i
  simp only [mem_blockSupport,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨c,hc⟩,hb⟩
    have h : c = b := (legal c i hc).symm.trans hb
    subst c
    exact hc
  · intro hb
    exact ⟨⟨b,hb⟩,legal b i hb⟩

/-- Sum-of-degrees bound for fixing variables above the threshold A*q.
A is the rounded-up normalized mean incidence and q is the rounded-up
square-root logarithm. No assumption of uniform incidence frequencies. -/
theorem high_incidence_count {V : Type} [Fintype V] (degree : V → ℕ)
    (n A q : ℕ) (hA : 0 < A) (hmean : (∑ v, degree v) ≤ A*n) :
    ((Finset.univ.filter (fun v => A*q < degree v)).card)*q ≤ n := by
  classical
  let H := Finset.univ.filter (fun v => A*q < degree v)
  have H₁ : H.card*(A*q) ≤ ∑ v ∈ H, degree v := by
    calc
      _ = ∑ _v ∈ H, A*q := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v hv =>
        (Finset.mem_filter.mp hv).2.le
  have H₂ : (∑ v ∈ H, degree v) ≤ ∑ v, degree v :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hc : A*(H.card*q) ≤ A*n := by
    simpa [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using (H₁.trans (H₂.trans hmean))
  exact Nat.le_of_mul_le_mul_left hc hA

#print axioms degree_arrays_bound
#print axioms blocks_partition
#print axioms blocks_card_sum
#print axioms blocks_of_union
#print axioms high_incidence_count
end SharpETH.Compact
