import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-! MAIN's truncated signed Boolean-difference sum. Each assignment has
its own polynomial. No division, field cardinality or reducedness is used. -/

namespace Paper7.MainDifferences

open scoped BigOperators
open MvPolynomial

variable {V R : Type} [DecidableEq V] [CommRing R]

def hit (S A : Finset V) : R := if S⊆A then 1 else 0

def point (A : Finset V) (v : V) : R := if v∈A then 1 else 0

def diff (E : Finset V) (f : Finset V→R) := ∑ D∈E.powerset, (-1:R)^D.card*f (E \ D)

theorem diff_hit (E S : Finset V) :
    diff E (hit S : Finset V→R) = if S=E then 1 else 0 := by
  classical
  by_cases hs : S⊆E
  · let z (v : V) : R := if v∉S then 1 else 0
    have hv (D : Finset V) : (hit S (E \ D) : R)=∏ v∈D, z v := by
      have h : S⊆E \ D ↔ ∀v∈D, v∉S := by
        constructor
        · intro hh v hd hv
          exact (Finset.mem_sdiff.mp (hh hv)).2 hd
        · intro hh v hvs
          exact Finset.mem_sdiff.mpr ⟨hs hvs,fun hd => hh v hd hvs⟩
      simp only [hit,h,z,Finset.prod_boole]
    have ht (v : V) : 1-z v = if v∈S then (1:R) else 0 := by by_cases h : v∈S <;> simp [z,h]
    calc
      _ = ∑ D∈E.powerset, (-1:R)^D.card*(∏ v∈D, z v) := by simp only [diff,hv]
      _ = ∏ v∈E, (1-z v) := by simpa using (Finset.prod_sub (fun _ : V => (1:R)) z E).symm
      _ = _ := by
        simp only [ht,Finset.prod_boole]
        by_cases eq : S=E
        · subst E; simp
        · rw [if_neg eq,if_neg (show ¬(∀v∈E, v∈S) from fun h => eq (Finset.Subset.antisymm hs h))]
  · have eq : S≠E := fun h => hs (by rw [h])
    have hz (D : Finset V) : (hit S (E \ D) : R)=0 := if_neg (fun h => hs (h.trans Finset.sdiff_subset))
    simp [diff,hz,eq]

theorem monomial_at (A : Finset V) (s : V→₀ℕ) (c : R) :
    eval (point A) (monomial s c)=c*(hit s.support A : R) := by
  rw [eval_monomial]
  congr 1
  unfold Finsupp.prod
  calc
    _ = ∏ v∈s.support, (if v∈A then (1:R) else 0) := Finset.prod_congr rfl (by
      intro v hv
      have ne := Finsupp.mem_support_iff.mp hv
      by_cases mem : v∈A <;> simp [point,mem,ne])
    _ = _ := by
      have h : (∀ v∈s.support, v∈A) ↔ s.support⊆A := ⟨fun h _ hv => h _ hv,fun h _ hv => h hv⟩
      simp only [Finset.prod_boole,hit,h]

theorem expansion (A : Finset V) (p : MvPolynomial V R) :
    eval (point A) p = ∑ s∈p.support, coeff s p * (hit s.support A : R) := by
  calc
    _ = eval (point A) (∑ s∈p.support, monomial s (coeff s p)) :=
      congrArg _ p.support_sum_monomial_coeff.symm
    _ = _ := by rw [map_sum]; simp only [monomial_at]

theorem diff_coefficient (E : Finset V) (p : MvPolynomial V R) :
    diff E (fun A => eval (point A) p) =
      ∑ s∈p.support, if s.support=E then coeff s p else 0 := by
  unfold diff
  simp_rw [expansion,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = coeff s p*diff E (hit s.support) := by
      simp only [diff,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [diff_hit]; split <;> simp

omit [DecidableEq V] in
theorem card_support_le_degree (p : MvPolynomial V R) {s : V→₀ℕ} (h : s∈p.support) :
    s.support.card≤p.totalDegree := by
  apply le_trans _ (le_totalDegree h)
  change s.support.card ≤ ∑ v∈s.support, s v
  calc
    _ = ∑ _v∈s.support, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))

theorem reconstruct (A : Finset V) (p : MvPolynomial V R) (q : ℕ) (hp : p.totalDegree≤q) :
    eval (point A) p = ∑ E∈A.powerset.filter (fun E => E.card≤q), diff E (fun U => eval (point U) p) := by
  rw [expansion]
  simp_rw [diff_coefficient]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hq := (card_support_le_degree p hs).trans hp
  by_cases h : s.support⊆A
  · have hm : s.support∈A.powerset.filter (fun E => E.card≤q) := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h,hq⟩
    simp [hit,h,hm,Finset.sum_ite_eq]
  · have hm : s.support∉A.powerset.filter (fun E => E.card≤q) := fun he => h (Finset.mem_powerset.mp (Finset.mem_filter.mp he).1)
    simp [hit,h,hm,Finset.sum_ite_eq]

/-- Signed restrictions indexed by a touched set E and its deleted subset D.
Writing U=E\D recovers the ordinary index U⊆E and sign (-1)^(|E|-|U|). -/
theorem summed [Fintype V] (p : Finset V→MvPolynomial V R) (q : ℕ) (deg : ∀ A, (p A).totalDegree≤q) :
    ∑ A, eval (point A) (p A) =
      ∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤q), ∑ D∈E.powerset,
        (-1:R)^D.card * ∑ A∈Finset.univ.filter (fun A : Finset V => E⊆A), eval (point (E \ D)) (p A) := by
  classical
  let touched := Finset.univ.filter (fun E : Finset V => E.card≤q)
  have hr (A : Finset V) : A.powerset.filter (fun E => E.card≤q) = touched.filter (fun E => E⊆A) := by
    ext E
    simp [touched,and_comm]
  calc
    _ = ∑ A, ∑ E∈touched, if E⊆A then diff E (fun U => eval (point U) (p A)) else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [reconstruct A (p A) q (deg A),hr,Finset.sum_filter]
    _ = ∑ E∈touched, ∑ A, if E⊆A then diff E (fun U => eval (point U) (p A)) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro E _
      rw [← Finset.sum_filter]
      unfold diff
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D _
      exact (Finset.mul_sum _ _ _).symm

end Paper7.MainDifferences

#print axioms Paper7.MainDifferences.diff_hit
#print axioms Paper7.MainDifferences.reconstruct
#print axioms Paper7.MainDifferences.summed
