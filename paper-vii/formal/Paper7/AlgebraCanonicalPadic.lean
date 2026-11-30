import Paper7.AlgebraCanonicalRanks
import Mathlib.NumberTheory.Padics.RingHoms

/-! P5 in the actual 2-adic integers, ordinary binary word rings, and
unramified extensions followed by a jet-truncated variable. -/

namespace Paper7.CanonicalLift

open AlgebraCapacity Filtered
open scoped BigOperators Matrix Polynomial

theorem padic_smith (h b : ℕ) :
    ∃ t : RectSmith (selectedMatrix ℤ_[2] h b), ∃ e : Fin t.k ≃ Fin (q h),
      ∀ i, t.weight i=if (e i).val=0 then (2:ℤ_[2])^beta h b else -(2:ℤ_[2])^creation h b := by
  apply selected_smith (PadicInt.toZMod (p:=2)) (by decide)
  intro x hx
  apply (IsLocalRing.residue_ne_zero_iff_isUnit x).mp
  intro hz
  apply hx
  rw [PadicInt.toZMod_eq_residueField_comp_residue,RingHom.comp_apply,hz,map_zero]

theorem binary_rank (h b p : ℕ) (hp : 0<p) :
    IsLeast {k | Factors (selectedMatrix (ZMod (2^p)) h b) k} (width h b p) :=
  coefficient_rank (binaryWord p hp) h b

theorem mixed_rank (h b p ell : ℕ) (hp : 0<p) (hl : 0<ell)
    (f : Polynomial (ZMod (2^p))) (hf : f.Monic)
    [Fact (Irreducible (f.map (binaryReduction p hp)))] :
    IsLeast {k | Factors (selectedMatrix (Jet (AdjoinRoot f) ell) h b) k} (width h b p) :=
  jet_rank (unramifiedWord (binaryWord p hp) f hf) hl h b

#print axioms padic_smith
#print axioms binary_rank
#print axioms mixed_rank

end Paper7.CanonicalLift
