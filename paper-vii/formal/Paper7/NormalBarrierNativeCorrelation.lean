import Paper7.NormalBarrierNativePrecision
import Paper7.NormalBarrierMixedCuts

/-! The phase and mixed-cut approximation bounds refer directly to
the least significant bit of the actual positive reflected source return. -/
noncomputable section
namespace Paper7.NormalBarrier.ParityWindow
open DNNF CircuitOrdinary Fourier SourceSeats ExposureSeats
variable {I:Type} [Fintype I] [LinearOrder I] (G:Graph I)
variable {k r b n:ℕ} {R:Type} [CommRing R]
  (l:V (computer G)→SourceSeats.Word (k+2) r) (c:E (computer G)→SourceSeats.Word (k+2) r)
  (slots:E (computer G)×Bool ↪ Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (classes:∀e,cell (seat (slots e) 0)=originalClass (own (computer G)) l c e)
  (pol:Units slots→Bool) (g₀:Fin r) (core:∀v,l v 0=g₀) (ψ:R→+*ZMod 2) (φ:TruncatedProbeMenu.Base→+*R)

def observed (z:Cube I) : ℂ := if ψ (actual (n:=n) G l c slots good classes pol g₀ (Fourier.asBool z))=0 then 0 else 1

include φ core in
theorem observed_bit (z:Cube I) : observed (n:=n) G l c slots good classes pol g₀ ψ z=target G z := by
  have nilpotent : (2:ZMod 2)^((k+2)+1)=0:=by rw [show (2:ZMod 2)=0 by decide,zero_pow (by omega)]
  rw [observed,quotient_bit (n:=n) G l c slots good classes pol g₀ core ψ φ nilpotent]
  by_cases eq:Crossing.quadratic G (Fourier.asBool z)=0 <;> simp [target,eq]

include φ core in
theorem observed_error {J:Type} [Fintype J] [Nonempty J] (t:J→Term I) :
    (1-rho (minRank G t))/2≤
      meanR (fun z=>‖value t z-observed (n:=n) G l c slots good classes pol g₀ ψ z‖)+
      rho (minRank G t)*Real.sqrt (energyA t*energyB t) := by
  simp only [observed_bit (n:=n) G l c slots good classes pol g₀ core ψ φ]
  exact approximation G t

end Paper7.NormalBarrier.ParityWindow
#print axioms Paper7.NormalBarrier.ParityWindow.observed_error
