import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Sequences

/-! Simultaneous bounded-pole compactness at 2 and exact descent of a
finite-variable system of rational polynomial equations to the complex
numbers. The equation index set itself may be infinite. -/

namespace Paper7.NativeCompact

open MvPolynomial Filter Set
open scoped Topology

variable {I J : Type} [Fintype I]

omit [Fintype I] in
private theorem continuous_parameter (P : MvPolynomial I ℚ) : Continuous (fun x : I→ℚ_[2] => aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous (fun _ : I→ℚ_[2] => (a:ℚ_[2])))
  | add P Q hp hq => simpa only [map_add] using hp.add hq
  | mul_X P i h =>
    simpa only [map_mul,aeval_X] using h.mul (continuous_apply i)

theorem compact_limit (P : J → MvPolynomial I ℚ) (z : J → ℚ) (B : ℝ)
    (approx : ∀p : ℕ,∃ x : I → ℚ_[2],(∀i,‖x i‖≤B) ∧
      ∀j,‖aeval x (P j)-(z j:ℚ_[2])‖ ≤ (1/2:ℝ)^p) :
    ∃x : I→ℚ_[2],(∀i,‖x i‖≤B) ∧ ∀j,aeval x (P j)=(z j:ℚ_[2]) := by
  classical
  choose c bound small using approx
  let Ball := Metric.closedBall (0:ℚ_[2]) B
  letI : CompactSpace Ball := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let seq (p : ℕ) (i : I) : Ball := ⟨c p i,by simpa [Ball,Metric.mem_closedBall,dist_zero_right] using bound p i⟩
  obtain ⟨t,f,hf,ht⟩ := CompactSpace.tendsto_subseq seq
  let x (i : I) : ℚ_[2] := (t i).val
  have hx (i : I) : ‖x i‖≤B := by
    have hh : dist (x i) 0≤B := (t i).property
    simpa only [dist_zero_right] using hh
  refine ⟨x,hx,?_⟩
  intro j
  have hparam : Tendsto (fun k i => c (f k) i) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (continuous_subtype_val.tendsto _).comp ((continuous_apply i).tendsto _ |>.comp ht)
  have hval := ((continuous_parameter (P j)).tendsto x).comp hparam
  have hzero := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).comp hf.tendsto_atTop
  have htarget : Tendsto (fun k => aeval (c (f k)) (P j)) atTop (𝓝 (z j:ℚ_[2])) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => small (f k) j) hzero
  exact tendsto_nhds_unique hval htarget

/-- A rational polynomial system realized in any characteristic-zero
extension is realized at a complex point. Properness of its rational ideal
and the weak Nullstellensatz give all the equations at once. -/
theorem complex_descent {F : Type} [Field F] [Algebra ℚ F]
    (P : J → MvPolynomial I ℚ) (z : J → ℚ) (x : I→F) (h : ∀j,aeval x (P j)=algebraMap ℚ F (z j)) :
    ∃t : I→ℂ,∀j,aeval t (P j)=(z j:ℂ) := by
  let G := fun j => P j-C (z j)
  let M : Ideal (MvPolynomial I ℚ) := Ideal.span (Set.range G)
  have cap : M≤RingHom.ker (aeval x : MvPolynomial I ℚ →ₐ[ℚ] F).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change aeval x (P j-C (z j))=0
    simp [h]
  have proper : M≠⊤ := by
    intro he
    have h1 := cap (show 1∈M by rw [he]; trivial)
    change (aeval x) 1=0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨L,hl,hL⟩ := Ideal.exists_le_maximal M proper
  obtain ⟨t,ht⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hl
  refine ⟨t,fun j => ?_⟩
  have member := hL (Ideal.subset_span (Set.mem_range_self j) : G j∈M)
  rw [ht] at member
  have hh := (mem_vanishingIdeal_singleton_iff t (G j)).mp member
  simpa [G,sub_eq_zero] using hh

/-- Among finitely many discrete topologies one works at arbitrarily large
precision and hence at each precision, by monotonicity of the tolerance. -/
theorem fixed_topology {A : Type} [Finite A] (good : A→ℕ→Prop)
    (lower : ∀a p q,p≤q → good a q → good a p)
    (supply : ∀p,∃a,good a p) : ∃a,∀p,good a p := by
  classical
  letI := Fintype.ofFinite A
  by_contra! h
  choose n hn using h
  obtain ⟨a,ha⟩ := supply (∑i,n i)
  exact hn a (lower a _ _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) ha)

#print axioms compact_limit
#print axioms complex_descent
#print axioms fixed_topology

end Paper7.NativeCompact
