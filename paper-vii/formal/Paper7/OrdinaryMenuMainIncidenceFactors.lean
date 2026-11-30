import Paper7.OrdinaryMenuOrderedMainReadout
import Paper7.OrdinaryMenuMainIncidenceSemantics

/-! The exact Boolean clause polynomial in the original signed incidence
source, before specializing any physical scope or finite order. -/
noncomputable section
namespace Paper7.MainIncidenceFactors
open MainUniform MainGroups
open scoped Classical BigOperators

theorem formula {L : Type} [CommRing L] (s : MarkedIncidence.Source)
    (f : Fin s.c.F) :
    s.d.formula (S:=L) f=
      OrdinaryMenuPublic.OrderedMainReadout.boolFactor
        (fun j : MainUniform.ScanLayout.Occ s.c f=>s.sign j.val) := by
  classical
  unfold GroupTerms.Data.formula OrdinaryMenuPublic.OrderedMainReadout.boolFactor
  rfl

end Paper7.MainIncidenceFactors
#print axioms Paper7.MainIncidenceFactors.formula
