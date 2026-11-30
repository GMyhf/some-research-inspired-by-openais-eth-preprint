import SharpFixedConcreteMaskEquiv

namespace SharpETH.Fixed.ConcreteNative
noncomputable section
open Paper7 NativeDfsActive FinitePrecision PermissionCoordinateInput
open Concrete Incidence NativeIncidence
open scoped Classical

variable {n : ℕ} {F : Formula (Fin n)}

theorem exact_counts_at_native_root (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (hn : 0<n) (descriptor : List Bool) :
    let h := (countingJob (input cs hd hc hn) descriptor (emittedKind cs)).job
    h.arr 0 0 =
      (Fintype.card {w : (Wire F→Bool) // graphOK F w} : Word (n+1)) := by
  intro h
  have h₁ := coefficient_zero (input cs hd hc hn) descriptor (emittedKind cs)
  have h₂ := actual_scalar_card (input cs hd hc hn) (emittedKind cs)
  have h₃ := Nat.card_congr (concreteMaskEquiv cs hd hc hn)
  have hf : Nat.card {w : (Wire F→Bool) // graphOK F w} = Fintype.card {w : (Wire F→Bool) // graphOK F w} :=
    Nat.card_eq_fintype_card
  change h.arr 0 0 = _ at h₁
  exact h₁.trans (h₂.trans (congrArg (fun i : ℕ => (i : Word (n+1))) (h₃.trans hf)))

theorem actual_D1_count_word (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (hn : 0<n) (descriptor : List Bool) :
    let h := (countingJob (input cs hd hc hn) descriptor (emittedKind cs)).job
    (h.g.p = n+1 ∧ h.g.ell=1) ∧
    h.answer=NativeBinary.encode (n+1) (h.arr 0 0) ∧
    ((show Word (n+1) from h.arr 0 0) * ((2^(unusedCount F) : ℕ) : Word (n+1))).val = sourceCount F := by
  intro h
  refine ⟨⟨rfl,rfl⟩,?_,?_⟩
  · change words (n+1) 1 (fun j=>h.arr j 0)=_
    simp [words]
  · have ha : h.arr 0 0 =
        (Fintype.card {w : (Wire F→Bool) // graphOK F w} : Word (n+1)) :=
      exact_counts_at_native_root cs hd hc hn descriptor
    rw [ha,←Nat.cast_mul]
    have hc₀ : sourceCount F =
        (Fintype.card {w : (Wire F→Bool) // graphOK F w}) * 2^(unusedCount F) :=
      count_unused_factor F
    rw [←hc₀]
    apply canonical_residue n (n+1) (sourceCount F) le_rfl
    simpa only [Fintype.card_fin] using source_count_le F

#print axioms exact_counts_at_native_root
#print axioms actual_D1_count_word
end
end SharpETH.Fixed.ConcreteNative



