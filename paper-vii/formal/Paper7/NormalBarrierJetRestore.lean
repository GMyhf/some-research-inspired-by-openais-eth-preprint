import Paper7.NativeDfsRootBaseRing

/-! Returning every original coefficient reconstructs the same jet.
This small ring lemma keeps the subsequent machine proof independent
of the expanded source syntax. -/
noncomputable section
namespace Paper7.NormalBarrier.JetRestore
open NativeDfsLeaf PermissionJetRingRegisters MainReconstruction FinitePrecision Polynomial
open scoped Polynomial BigOperators

theorem complete (p ell : ℕ) (x : Jet (Word p) ell) :
    RootWord.input p ell (fun j=>AlgebraCapacity.quotientCoeff (monic_X_pow ell) j x)=x := by
  obtain ⟨P,rfl⟩:=AdjoinRoot.mk_surjective x
  change AdjoinRoot.mk _ (∑i:Fin ell,monomial i.val ((P %ₘ (X:Polynomial (Word p))^ell).coeff i.val))=_
  rw [sum_modByMonic_coeff (monic_X_pow ell) (degree_X_pow_le ell)]
  exact AdjoinRoot.mk_leftInverse (monic_X_pow ell) (AdjoinRoot.mk _ P)

theorem from_cells (p ell : ℕ) (x : Jet (Word p) ell) (f : ℕ→Word p)
    (same : ∀j:Fin ell,f j.val=readJet ell j x) : RootWord.input p ell f=x := by
  have eq_:(fun j:Fin ell=>f j.val)=(fun j:Fin ell=>AlgebraCapacity.quotientCoeff (monic_X_pow ell) j.val x):=
    funext same
  calc
    _=RootWord.input p ell (fun j=>AlgebraCapacity.quotientCoeff (monic_X_pow ell) j x):=
      congrArg (fun q=>takeJet ell (JetEntrances.representative q)) eq_
    _=x:=complete p ell x

end Paper7.NormalBarrier.JetRestore
#print axioms Paper7.NormalBarrier.JetRestore.complete
