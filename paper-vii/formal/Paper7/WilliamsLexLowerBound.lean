import Paper7.WilliamsLexLanguage
import Paper7.WilliamsLexHardwireFee
import Paper7.WilliamsCertificateExponential

/-! The lower bound concerns decision circuits, measured on the full raw input
length, with one physical oracle language and one fixed positive exponent. -/
noncomputable section
namespace Paper7.WilliamsLex
open WilliamsHierarchy WilliamsTableau WilliamsCertificate CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages Filter
theorem decision_lower_bound (G:ExactWidth.RawCircuits):
    ∃L:Language,EwithNP L ∧ ∃ε:ℝ,0<ε ∧ HardExponent L ε:=by
  obtain ⟨X,_,p,a,pos,run_,J,jp,hard⟩:=exponential_histories G
  obtain ⟨O,np,ok⟩:=selects p
  let L:=language p a O;let K:=2*a+1+InputFile.bias p a
  obtain ⟨ε,ep,lower⟩:=hardwire_fee K J jp
  refine ⟨L,physical p a O np,ε,ep,?_⟩
  by_contra fail
  obtain ⟨N,small⟩:=eventually_atTop.mp ((hardness_negated L ε).mp fail)
  obtain ⟨M,fees⟩:=eventually_atTop.mp lower
  obtain ⟨x,high,yes,hard_⟩:=hard (max N M)
  let n:=x.length;let w:=witnessWidth p a n;let m:=n+w
  have where_:N≤m:=((Nat.le_max_left ..).trans high).trans (Nat.le_add_right ..)
  obtain ⟨C,right,cheap⟩:=small m where_
  let D:=CircuitWilliams.restrictInstance x.get C
  have evaluated:D.eval=selector p O (base a pos x):=by
    funext y;rw [(CircuitWilliams.restricted x.get C).2 y]
    exact Bool.eq_iff_iff.mpr ((right (Fin.append x.get y)).trans (on_bits p a pos O x y))
  have valid:=ok (base a pos x) ((run_ x).mpr yes)
  have wit:witnessed p a pos x D:=by
    exact Eq.mpr (congrArg (fun Z:Wire p (base a pos x).h (base a pos x).d=>
      Valid (CircuitLanguages.Fields.word x) (decodeTable (base a pos x).time_room Z)) evaluated) valid
  have cap:m≤K*(n+1):=by
    change n+witnessWidth p a n≤(2*a+1+InputFile.bias p a)*(n+1)
    rw [InputFile.position];nlinarith [Nat.zero_le ((InputFile.bias p a)*n)]
  have g:=fees n ((Nat.le_max_right ..).trans high) m cap C.gates cheap
  have charged:D.gates=n+C.gates:=(CircuitWilliams.restricted x.get C).1
  exact (Nat.not_lt_of_ge (charged ▸ g)) (hard_ D wit)
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.decision_lower_bound
