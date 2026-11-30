import Paper7.OrdinaryMenuAcquisition
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Fixing an arbitrary private random tape reduces the decoder to the two
ordinary executions of the same public receiver. Under the equal input prior
the two correctness indicators add to one on every tape. -/
noncomputable section
namespace Paper7.OrdinaryMenuReceiver
open FinitePrecision MeasureTheory
variable {I S Ω:Type} {width:I→ℕ} {val:(i:I)→Bool→Word (width i)} {cap:ℕ}
variable (D:Ω→Receiver width val S cap) (start:Ω→S)
  (result:Ω→Bool→Bool) (tr:Ω→Bool→List S)
  (run_:∀x v,(D x).Run v (start x) (tr x v) (result x v))
  (b:ℕ) (agree:∀i,AgreeAt b (val i))
  (ordinary:∀x s,s∈tr x false→((D x).view s).k+((D x).view s).loss≤b)

include run_ agree ordinary in
theorem tape (x:Ω):tr x false=tr x true ∧ result x false=result x true:=
  (D x).low_only (run_ x false) (run_ x true) b agree (ordinary x)

def correct (prediction bit:Bool):ℝ:=if prediction=bit then 1 else 0
include run_ agree ordinary in
theorem fair [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]:
    (∫x,(correct (result x false) false+correct (result x true) true)/2 ∂μ)=1/2:=by
  have each (x:Ω):(correct (result x false) false+correct (result x true) true)/2=1/2:=by
    rw [(tape D start result tr run_ b agree ordinary x).2]
    cases result x true <;>norm_num [correct]
  simp only [each,integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul]

end Paper7.OrdinaryMenuReceiver
#print axioms Paper7.OrdinaryMenuReceiver.fair
