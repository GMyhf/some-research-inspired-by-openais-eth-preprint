import Paper7.AlgebraFourierProtocol
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Reduction of arbitrary random tapes on a probability space to finitely
many attainable input/output tables, preserving each individual input's
error probability and the worst-case interaction cost. -/

namespace Paper7.FourierProtocol

open MeasureTheory
open scoped BigOperators

theorem aggregate {X Y Ω : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω→Tree X Y)
    (hm : ∀x y, MeasurableSet {o | (p o).eval x y=true})
    (C : ℕ) (hc : ∀o,(p o).depth≤C) :
    ∃ (ρ : (X→Y→Bool)→ℝ) (t : (X→Y→Bool)→Tree X Y),
      (∀b,0≤ρ b) ∧ (∑b,ρ b=1) ∧ (∀b,(t b).depth≤C) ∧
      ∀ x y (v : Bool), (∑b,if (t b).eval x y≠v then ρ b else 0)=
        μ.real {o | (p o).eval x y≠v} := by
  classical
  let f (o : Ω) : X→Y→Bool := (p o).eval
  have hf (b : X→Y→Bool) : MeasurableSet (f ⁻¹' {b}) := by
    have he : f ⁻¹' {b}=⋂x,⋂y,{o | (p o).eval x y=b x y} := by
      ext o; simp [f,funext_iff]
    rw [he]
    apply MeasurableSet.iInter
    intro x; apply MeasurableSet.iInter; intro y
    cases e : b x y with
    | true => exact hm x y
    | false =>
      convert (hm x y).compl using 1
      ext o; simp
  let t (b : X→Y→Bool) : Tree X Y :=
    if e : ∃o,f o=b then p e.choose else .leaf (fun _ => false)
  let ρ (b : X→Y→Bool) := μ.real (f ⁻¹' {b})
  refine ⟨ρ,t,fun _ => measureReal_nonneg,?_,?_,?_⟩
  · dsimp only [ρ]
    rw [sum_measureReal_preimage_singleton _ (fun b _ => hf b) (fun _ _ => measure_ne_top _ _)]
    simp
  · intro b; dsimp only [t]; split_ifs with h
    · exact hc _
    · exact Nat.zero_le _
  · intro x y v
    have he (b : X→Y→Bool) : (if (t b).eval x y≠v then ρ b else 0)=
        if b x y≠v then ρ b else 0 := by
      by_cases h : ∃o,f o=b
      · rw [show t b=p h.choose by simp [t,h]]
        change (if f h.choose x y≠v then ρ b else 0)=_
        rw [h.choose_spec]
      · have hz : f ⁻¹' {b}=∅ := by
          ext o; simp; exact fun ho => h ⟨o,ho⟩
        have hr : ρ b=0 := by simp [ρ,hz]
        simp [hr]
    simp_rw [he]
    rw [←Finset.sum_filter]
    change (∑b∈Finset.univ.filter (fun b : X→Y→Bool => b x y≠v),μ.real (f ⁻¹' {b}))=_
    rw [sum_measureReal_preimage_singleton _ (fun b _ => hf b) (fun _ _ => measure_ne_top _ _)]
    congr 1
    ext o; simp [f]

#print axioms aggregate

end Paper7.FourierProtocol
