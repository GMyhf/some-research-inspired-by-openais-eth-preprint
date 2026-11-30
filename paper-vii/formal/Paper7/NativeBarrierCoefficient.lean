import Paper7.NativeBarrierObserved
import Paper7.NativeBarrierP5
import Paper7.NativeBarrierRoot
import Paper7.AlgebraCanonicalPadic

namespace Paper7.NativeBarrier
open AlgebraCapacity SourceSeats CanonicalLift Filtered
variable {R K:Type} [CommRing R] [Field K] {p h k r b:ℕ}

noncomputable def coefficientBase (w:CoefficientWord R K p):TruncatedProbeMenu.Base→+*R:=
  (TruncatedProbeMenu.residueCast w.truncates).comp (TruncatedProbeMenu.reduce p)

theorem actual_rank (γ:Word (k+1) r) (copies:Ports h↪Fin b) (w:CoefficientWord R K p):
    IsLeast {z|Factors (observed (R:=R) γ copies) z} (registerWidth h p):=
  observed_rank γ copies w (coefficientBase w)

theorem binary_creation (γ:Word (k+1) r) (copies:Ports h↪Fin b):
    IsLeast {z|Factors (observed (R:=ZMod (2^precision h)) γ copies) z} 1:=by
  have all_:=actual_rank γ copies (binaryWord (precision h) (by unfold precision;omega))
  simpa only [(register_jump h).1] using all_

theorem binary_higher (γ:Word (k+1) r) (copies:Ports h↪Fin b) (more:precision h<p):
    IsLeast {z|Factors (observed (R:=ZMod (2^p)) γ copies) z} (q h):=by
  have positive:0<p:=by unfold precision at more;omega
  simpa only [(register_jump h).2 p more] using actual_rank γ copies (binaryWord p positive)

theorem unramified_rank (γ:Word (k+1) r) (copies:Ports h↪Fin b) (hp:0<p)
    (f:Polynomial (ZMod (2^p))) (hf:f.Monic)
    [Fact (Irreducible (f.map (binaryReduction p hp)))]:
    IsLeast {z|Factors (observed (R:=AdjoinRoot f) γ copies) z} (registerWidth h p):=
  actual_rank γ copies (unramifiedWord (binaryWord p hp) f hf)

theorem p5_actual_rank (γ:Word (k+1) r) (copies:NativeBarrierP5.Ports h↪Fin b)
    (base:ℕ) (w:CoefficientWord R K p):
    IsLeast {z|Factors (NativeBarrierP5.observed (R:=R) γ copies base) z} (width h base p):=
  NativeBarrierP5.actual_rank γ copies base w (coefficientBase w)

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.binary_creation
#print axioms Paper7.NativeBarrier.binary_higher
#print axioms Paper7.NativeBarrier.unramified_rank
#print axioms Paper7.NativeBarrier.p5_actual_rank
