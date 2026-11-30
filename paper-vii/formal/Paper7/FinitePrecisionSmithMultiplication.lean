import Paper7.FinitePrecisionSmithSolveCorrect
import Paper7.NativeWordJetCoordinates
import Paper7.FinitePrecisionSmithJetRows

/-! Actual multiplication by a fixed supplied divisor in every finite free
coefficient order, including the original monic-extension jet order. -/
namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix
open TruncatedProbeMenu NativeFinite Polynomial

variable {A : Type} [CommRing A] [Algebra Base A] {m p : ℕ}
  (b : Module.Basis (Fin m) Base A)

noncomputable def multiplier (d : NativeWords.Word A p) : Rect p m m :=
  fun k j => ∑ i, coord b p d i*TruncatedProbeMenu.reduce p (b.repr (b i*b j) k)

theorem multiplier_action (d x : NativeWords.Word A p) :
    multiplier b d *ᵥ coord b p x = coord b p (d*x) := by
  funext k
  rw [coord_mul]
  unfold Matrix.mulVec dotProduct multiplier
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem multiple_iff (d y : NativeWords.Word A p) :
    (∃ x, d*x=y) ↔ Compatible (multiplier b d) (coord b p y) := by
  rw [←solutions_exist]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨coord b p x,multiplier_action b d x⟩
  · rintro ⟨v,h⟩
    refine ⟨pack b p v,coord_injective b p ?_⟩
    rw [←multiplier_action,show coord b p (pack b p v)=v from funext (coord_pack b p v)]
    exact h

theorem multiple_selection (d y : NativeWords.Word A p) (t : Vec p m) (feasible : ∃ x, d*x=y) :
    d*pack b p (solve p m (multiplier b d) (coord b p y) t).value = y := by
  have existsVec := (solutions_exist _ _).mpr ((multiple_iff b d y).mp feasible)
  apply coord_injective b p
  rw [←multiplier_action,show ∀ u, coord b p (pack b p u)=u from fun u => funext (coord_pack b p u)]
  exact solve_correct m _ _ t existsVec

noncomputable def originalBasis {n ell : ℕ} (f : Base[X]) (hm : f.Monic) (deg : f.natDegree=n+1) :
    Module.Basis (Fin ((n+1)*ell)) Base (NativeOrder.Coeff f ell) :=
  (NativeOrder.twoBasis hm (by omega) ell).reindex (((finCongr deg).prodCongr (Equiv.refl (Fin ell))).trans finProdFinEquiv)

/-- The coordinates are ordered by the actual extension/jet power basis. -/
theorem original_multiple {n ell : ℕ} (f : Base[X]) (hm : f.Monic) (deg : f.natDegree=n+1)
    (d y : NativeWords.Word (NativeOrder.Coeff f ell) p) :
    (∃ x, d*x=y) ↔ Compatible (multiplier (originalBasis (ell:=ell) f hm deg) d)
      (coord (originalBasis (ell:=ell) f hm deg) p y) :=
  multiple_iff _ _ _

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.original_multiple
#print axioms Paper7.FinitePrecision.SmithDigits.multiple_selection
