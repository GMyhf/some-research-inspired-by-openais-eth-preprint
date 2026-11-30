import Paper7.OrdinaryMenuOracleOnce
import Paper7.OrdinaryMenuCountOracleTransitions
import Paper7.OrdinaryMenuCountOracleMachine

/-! The original decision class with counting bits is the union over
one fixed #P function of the clocked deterministic oracle classes.
The single high-digit language simulates every such clock. Conversely
one fixed counting function answers it, even on malformed strings. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation
open ReductionLanguages Relativized NormalBarrier CountCases
def CountingDecision (K:Language):Prop:=∃F:Input→ℕ,SharpP F ∧ PolynomialDecision (CountBits.oracle F) K
theorem simulate {L A:Files.Word→Bool} (reply:Post L id (fun q=>[A q])) (K:Language)
    (accepted:PolynomialDecision A K):PolynomialDecision L K:=by
  obtain ⟨V,same⟩:=accepted
  obtain ⟨init,step,readout,correct,c,deg,stateBound⟩:=CountCases.simulation_run reply V
  have decision_:PolynomialDecision L (fun x=>SpaceCount.verdict V x=true):=by
    apply from_post init (fun x=>Nat.succ_pos _) _ ⟨c,deg,stateBound⟩ step readout
    refine ⟨V.coefficient+1,V.degree,fun x=>?_⟩
    change V.coefficient*(x.1+1)^V.degree+1≤(V.coefficient+1)*(x.1+1)^V.degree
    have hp:0<(x.1+1)^V.degree:=by positivity
    rw [Nat.add_mul,Nat.one_mul]
    omega
  obtain ⟨W,meaning⟩:=decision_
  exact ⟨W,fun x=>(same x).trans ((correct x).symm.trans (meaning x))⟩
theorem complete {L:Files.Word→Bool} (one:CountingLanguage.OneCount L)
    (hard:∀F:Input→ℕ,SharpP F→TableReduction L F):
    CountingDecision (fun x=>L (Fields.bits x)=true) ∧
    ∀K:Language,PolynomialDecision L K ↔ CountingDecision K:=by
  have member:Post (CountBits.oracle one.Z) Fields.bits (fun x=>[L (Fields.bits x)]):=
    Common.reindex (CountCases.count_post one) Fields.bits
  refine ⟨⟨one.Z,one.member,one_round _ member⟩,fun K=>⟨?_,?_⟩⟩
  · intro f
    exact ⟨one.Z,one.member,simulate (CountCases.count_post one) K f⟩
  · rintro ⟨F,h,known⟩
    exact simulate (CountCases.raw_bits (hard F h)) K known
end Paper7.OrdinaryMenuPublic.OraclePost
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.simulate
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.complete
