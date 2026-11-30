import Paper7.OrdinaryMenuMainScanReadout

/-! The common public jet row commutes with the complete original
measurement scan. This identity is proved before substituting the
large chronological scope and its concrete permission functions. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.MainScanReadout
open MainScan HeavyWords TwoPrinted
open scoped Classical BigOperators Polynomial

variable {N u J : ℕ} {A R : Type} [Fintype A] [DecidableEq A] [Field R]
  {W M : A→Type} [∀g,DecidableEq (W g)]
  [∀g,Fintype (M g)] [∀g,DecidableEq (M g)]
  (owner : Ports N→Word u A) (coord : Fin (u+1))
  (order : ∀g,Enumeration (W g)) (mu : ∀g,W g→M g)
  (allowed : ∀g,Finset (W g))
  (localValue : (g : A)→Words W→({p : Ports N // owner p coord=g}→Bool)→Polynomial R)
  (weight : Fin J→R)

theorem sum_actual (x : Ports N→Bool) :
    (∑y : Words M,OwnedReadout.jetValue owner
      (jet owner coord order mu allowed localValue weight y) x)=
      JetEntrances.read weight
        (∑y : Words M,(tupleScan order mu allowed
          (factors owner coord localValue x) y).1) := by
  simp only [actual_tuple,JetEntrances.read,Polynomial.finset_sum_coeff,Finset.mul_sum]
  exact Finset.sum_comm

end Paper7.OrdinaryMenuCore.Padded.MainScanReadout
#print axioms Paper7.OrdinaryMenuCore.Padded.MainScanReadout.sum_actual
