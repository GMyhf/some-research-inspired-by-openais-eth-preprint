import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Zero patterns of polynomial evaluations and fixed-topology contractions

The parameters may range over any field, including a finite field. A witness for
each occurring set gives a triangular evaluation argument. Padding monomials with
one extra symbol gives the binomial bound with the total-degree exponent.
-/

set_option maxHeartbeats 750000

namespace Paper7.CapacityPatterns

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {K σ ι : Type*} [Field K] [Fintype ι]

/-- The indices that evaluate to a nonzero element at the common parameter point. -/
def nonzeroPattern (f : ι → MvPolynomial σ K) (a : σ → K) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => eval a (f i) ≠ 0

@[simp]
theorem mem_nonzeroPattern (f : ι → MvPolynomial σ K) (a : σ → K) (i : ι) :
    i ∈ nonzeroPattern f a ↔ eval a (f i) ≠ 0 := by
  classical
  simp [nonzeroPattern]

/-- The type is finite even when the parameter field is infinite. -/
abbrev Occurring (f : ι → MvPolynomial σ K) := Set.range (nonzeroPattern f)

/-- A product chosen from one pattern; the empty product is one. -/
def patternProduct (f : ι → MvPolynomial σ K) (S : Finset ι) : MvPolynomial σ K :=
  ∏ i ∈ S, f i

theorem eval_patternProduct_ne_zero_iff (f : ι → MvPolynomial σ K)
    (S : Finset ι) (a : σ → K) :
    eval a (patternProduct f S) ≠ 0 ↔ S ⊆ nonzeroPattern f a := by
  classical
  simp only [patternProduct, map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i _ => (mem_nonzeroPattern f a i).symm

/-- The polynomial products indexed by all realized patterns are linearly independent. -/
theorem patternProducts_linearIndependent (f : ι → MvPolynomial σ K) :
    LinearIndependent K (fun S : Occurring f => patternProduct f S.1) := by
  classical
  letI : Fintype (Occurring f) := Fintype.ofInjective
    (fun S : Occurring f => S.1) Subtype.val_injective
  apply (Fintype.linearIndependent_iff (R := K)
    (v := fun S : Occurring f => patternProduct f S.1)).mpr
  intro c hc T
  by_contra hT
  let active := Finset.univ.filter fun U : Occurring f => c U ≠ 0
  have hactive : active.Nonempty := ⟨T, by simpa [active] using hT⟩
  obtain ⟨S, hS, hmin⟩ := active.exists_min_image (fun U => U.1.card) hactive
  have hcS : c S ≠ 0 := (Finset.mem_filter.mp hS).2
  obtain ⟨a, ha⟩ := S.property
  have hdiag : eval a (patternProduct f S.1) ≠ 0 :=
    (eval_patternProduct_ne_zero_iff f S.1 a).mpr (by rw [ha])
  have heval : (∑ U : Occurring f, c U * eval a (patternProduct f U.1)) = 0 := by
    simpa only [smul_eq_C_mul, map_sum, map_mul, eval_C, map_zero] using
      congrArg (eval a) hc
  have hsingle : (∑ U : Occurring f, c U * eval a (patternProduct f U.1)) =
      c S * eval a (patternProduct f S.1) := by
    apply Finset.sum_eq_single S
    · intro U _ hUS
      by_cases hcU : c U = 0
      · simp [hcU]
      · have hle : S.1.card ≤ U.1.card := hmin U (by simp [active, hcU])
        have he : eval a (patternProduct f U.1) = 0 := by
          by_contra hn
          have hsub := (eval_patternProduct_ne_zero_iff f U.1 a).mp hn
          rw [ha] at hsub
          exact hUS (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hle))
        simp [he]
    · simp
  exact (mul_ne_zero hcS hdiag) (hsingle.symm.trans heval)

theorem totalDegree_patternProduct_le (f : ι → MvPolynomial σ K) {D : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ D) (S : Finset ι) :
    (patternProduct f S).totalDegree ≤ Fintype.card ι * D := by
  calc
    (patternProduct f S).totalDegree ≤ ∑ i ∈ S, (f i).totalDegree :=
      totalDegree_finset_prod S f
    _ ≤ ∑ _i ∈ S, D := Finset.sum_le_sum fun i _ => hf i
    _ = S.card * D := by simp
    _ ≤ Fintype.card ι * D := Nat.mul_le_mul_right D (Finset.card_le_univ S)

/-- Bounded exponent vectors, including the zero exponent. -/
abbrev BoundedExponents (σ : Type*) (n : ℕ) :=
  {u : σ →₀ ℕ // u.sum (fun _ e => e) ≤ n}

/-- The unused degree is represented by copies of the extra symbol none. -/
def padExponents {n : ℕ} (u : BoundedExponents σ n) : Sym (Option σ) n :=
  ⟨u.1.toMultiset.map some + Multiset.replicate (n - u.1.toMultiset.card) none, by
    simpa only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      Finsupp.card_toMultiset] using Nat.add_sub_of_le u.2⟩

theorem padExponents_injective {n : ℕ} :
    Function.Injective (padExponents (σ := σ) (n := n)) := by
  classical
  intro u v h
  apply Subtype.ext
  ext i
  have hc := congrArg (fun s : Sym (Option σ) n => s.val.count (some i)) h
  simpa [padExponents, Multiset.count_map_eq_count' some _ (Option.some_injective _), Multiset.count_replicate] using hc

/-- Separate a multiset on an alphabet with an extra symbol into genuine
letters and the multiplicity of the extra symbol. -/
theorem splitOptionMultiset (s : Multiset (Option σ)) :
    ∃ (m : Multiset σ) (k : ℕ), s = m.map some + Multiset.replicate k none := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | cons a s ih =>
    obtain ⟨m, k, rfl⟩ := ih
    cases a with
    | none => exact ⟨m, k + 1, by simp [Multiset.replicate_succ]⟩
    | some a => exact ⟨a ::ₘ m, k, by simp⟩

theorem padExponents_surjective {n : ℕ} :
    Function.Surjective (padExponents (σ := σ) (n := n)) := by
  classical
  intro s
  obtain ⟨m, k, hm⟩ := splitOptionMultiset s.val
  have hn : m.card + k = n := by
    simpa only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate] using
      (congrArg Multiset.card hm).symm.trans s.property
  let u : BoundedExponents σ n := ⟨m.toFinsupp, by
    change m.toFinsupp.sum (fun _ => id) ≤ n
    rw [Multiset.toFinsupp_sum_eq]
    omega⟩
  refine ⟨u, Subtype.ext ?_⟩
  change (Finsupp.toMultiset m.toFinsupp).map some +
    Multiset.replicate (n - (Finsupp.toMultiset m.toFinsupp).card) none = s.val
  rw [Multiset.toFinsupp_toMultiset, hm, show n - m.card = k by omega]

/-- Exact dimension of the total-degree space, including zero variables or degree zero. -/
theorem finrank_restrictTotalDegree (K σ : Type*) [Field K] [Fintype σ] (n : ℕ) :
    Module.finrank K (restrictTotalDegree σ K n) = (n + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  letI := Fintype.ofInjective (padExponents (σ := σ) (n := n)) padExponents_injective
  calc
    Module.finrank K (restrictTotalDegree σ K n) = Fintype.card (BoundedExponents σ n) :=
      Module.finrank_eq_card_basis (basisRestrictSupport K _)
    _ = Fintype.card (Sym (Option σ) n) := Fintype.card_congr
      (Equiv.ofBijective _ ⟨padExponents_injective, padExponents_surjective⟩)
    _ = (Fintype.card σ + n).choose n := by
      rw [Sym.card_sym_eq_choose]
      congr 1
      simp
    _ = (n + Fintype.card σ).choose (Fintype.card σ) := by
      rw [Nat.add_comm]
      exact Nat.choose_symm_add

/-- A1: an explicit binomial upper bound for all zero/nonzero patterns. -/
theorem zeroPattern_card_le [Fintype σ] (f : ι → MvPolynomial σ K)
    (D : ℕ) (hf : ∀ i, (f i).totalDegree ≤ D) :
    Nat.card (Occurring f) ≤ (Fintype.card ι * D + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  letI : Fintype (Occurring f) := Fintype.ofInjective
    (fun S : Occurring f => S.1) Subtype.val_injective
  let n := Fintype.card ι * D
  let v (S : Occurring f) : restrictTotalDegree σ K n :=
    ⟨patternProduct f S.1,
      (mem_restrictTotalDegree σ n _).mpr (totalDegree_patternProduct_le f hf S.1)⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp (v := v)
    (restrictTotalDegree σ K n).subtype (patternProducts_linearIndependent f)
  rw [Nat.card_eq_fintype_card]
  exact hv.fintype_card_le_finrank.trans (finrank_restrictTotalDegree K σ n).le

section Contractions

variable {V H I P : Type*} [Fintype V]

/-- A fixed wiring picks one local table slot at each data vertex for each compatible
internal assignment. The parameters shared across all external inputs are the table
slots indexed by `P`. -/
def contractionPolynomial (K : Type*) [Field K]
    (compatible : I → Finset H) (slot : I → H → V → P) (x : I) : MvPolynomial P K :=
  ∑ h ∈ compatible x, ∏ v : V, X (slot x h v)

theorem eval_contractionPolynomial (compatible : I → Finset H)
    (slot : I → H → V → P) (a : P → K) (x : I) :
    eval a (contractionPolynomial K compatible slot x) =
      ∑ h ∈ compatible x, ∏ v : V, a (slot x h v) := by
  simp [contractionPolynomial]

theorem contractionPolynomial_totalDegree_le (compatible : I → Finset H)
    (slot : I → H → V → P) (x : I) :
    (contractionPolynomial K compatible slot x).totalDegree ≤ Fintype.card V := by
  classical
  apply totalDegree_finsetSum_le
  intro h _
  refine (totalDegree_finset_prod Finset.univ _).trans ?_
  simp [totalDegree_X]

/-- These are the externally distinguishable zero/nonzero predicates of the
actual scalar contractions, indexed by a common choice of the local table entries. -/
def contractionPattern [Fintype I] (compatible : I → Finset H)
    (slot : I → H → V → P) (a : P → K) : Finset I := by
  classical
  exact Finset.univ.filter fun x => (∑ h ∈ compatible x, ∏ v : V, a (slot x h v)) ≠ 0

/-- A2 with an arbitrary input information set. Taking `I = Fin w → Bool` gives
the fixed-topology bound with `2^w` external rows. -/
theorem contractionPattern_card_le [Fintype I] [Fintype P] (compatible : I → Finset H)
    (slot : I → H → V → P) :
    Nat.card (Set.range (contractionPattern (K := K) compatible slot)) ≤
      (Fintype.card I * Fintype.card V + Fintype.card P).choose (Fintype.card P) := by
  classical
  have h : contractionPattern (K := K) compatible slot =
      nonzeroPattern (contractionPolynomial K compatible slot) := by
    funext a
    ext x
    simp [contractionPattern, eval_contractionPolynomial]
  rw [h]
  exact zeroPattern_card_le _ _ (contractionPolynomial_totalDegree_le compatible slot)

theorem booleanContractionPattern_card_le [Fintype P] (w : ℕ)
    (compatible : (Fin w → Bool) → Finset H) (slot : (Fin w → Bool) → H → V → P) :
    Nat.card (Set.range (contractionPattern (K := K) compatible slot)) ≤
      (2 ^ w * Fintype.card V + Fintype.card P).choose (Fintype.card P) := by
  simpa using contractionPattern_card_le (K := K) compatible slot

end Contractions

end

end Paper7.CapacityPatterns

#print axioms Paper7.CapacityPatterns.mem_nonzeroPattern
#print axioms Paper7.CapacityPatterns.eval_patternProduct_ne_zero_iff
#print axioms Paper7.CapacityPatterns.patternProducts_linearIndependent
#print axioms Paper7.CapacityPatterns.totalDegree_patternProduct_le
#print axioms Paper7.CapacityPatterns.padExponents_injective
#print axioms Paper7.CapacityPatterns.splitOptionMultiset
#print axioms Paper7.CapacityPatterns.padExponents_surjective
#print axioms Paper7.CapacityPatterns.finrank_restrictTotalDegree
#print axioms Paper7.CapacityPatterns.zeroPattern_card_le
#print axioms Paper7.CapacityPatterns.eval_contractionPolynomial
#print axioms Paper7.CapacityPatterns.contractionPolynomial_totalDegree_le
#print axioms Paper7.CapacityPatterns.contractionPattern_card_le
#print axioms Paper7.CapacityPatterns.booleanContractionPattern_card_le
