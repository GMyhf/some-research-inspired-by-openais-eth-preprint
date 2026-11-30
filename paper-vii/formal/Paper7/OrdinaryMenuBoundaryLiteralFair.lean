import Paper7.OrdinaryMenuBoundaryLiteralObserver

/-! With equal prior on any two legal signed inputs of opposite target
bits, the two executions coincide at every private tape until the
public low-bit budget is exceeded. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
open DefinitionalCNF OrdinaryPermissions FinitePrecision OrdinaryMenuReceiver MeasureTheory
open scoped Classical
variable {X:Type} [Fintype X] [DecidableEq X] (s:Source X)
  {P I K Ω:Type} (A:P→Type) [∀p,CommRing (A p)] (base:∀p,TruncatedProbeMenu.Base→+*A p)
  (q:I→(p:P)×s.Read (A p)) (pair_:Bool→s.SignsFile)
  {cap:ℕ} (D:Ω→Receiver (fun i=>(q i).2.width) (words s A q pair_) K cap)
  (start:Ω→K) (result:Ω→Bool→Bool) (tr:Ω→Bool→List K)
  (run_:∀x e,(D x).Run e (start x) (tr x e) (result x e))
  (limited:∀x z,z∈tr x false→((D x).view z).k+((D x).view z).loss≤s.childPower)
include base run_ limited in
theorem transcripts (x:Ω):tr x false=tr x true ∧ result x false=result x true:=
  OrdinaryMenuReceiver.tape D start result tr run_ s.childPower (s.word_agreement A base q pair_) limited x
include base run_ limited in
theorem fair [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (target:s.SignsFile→Bool)
    (bit_:∀e:Bool,target (pair_ e)=e):
    (∫x,(correct (result x false) (target (pair_ false))+correct (result x true) (target (pair_ true)))/2 ∂μ)=1/2:=by
  simp only [bit_]
  exact OrdinaryMenuReceiver.fair D start result tr run_ s.childPower (s.word_agreement A base q pair_) limited μ
end Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.transcripts
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.fair
