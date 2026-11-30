import Paper7.WilliamsIKWTranscriptComparisonFiles
import Paper7.WilliamsIKWProtocolPlan
import Paper7.WilliamsIKWProtocolRegisters

/-! One response-file size polynomial covers all real named CNFs which
fit the horizon, independently of the supplied prover message. Both the
fixed request head and every variable response pin enter the gate bill. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript.TruthBudget
open WilliamsHierarchy NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitEncoding ReductionLanguages NativeValueOracle MainUniform SumCheck

def shortWidth (rs:Polynomial) (t:ℕ):ℕ:=Registers.M (rs.at_ t) t
def pins (rs:Polynomial) (t:ℕ):ℕ:=Responses.arity (rs.at_ t) (shortWidth rs t)
def requestLimit (rs:Polynomial) (t:ℕ):ℕ:=2*rs.at_ t+2*shortWidth rs t+2*rs.at_ t+3+pins rs t

theorem width_le {r s q t:ℕ} (a:r≤s) (b:q≤t):Registers.M r q≤Registers.M s t:=by
  unfold Registers.M Registers.height Registers.coordinate;gcongr

theorem arity_le {r s q t:ℕ} (a:r≤s) (b:q≤t):Responses.arity r q≤Responses.arity s t:=by
  unfold Responses.arity;gcongr

theorem costs (rs:Polynomial):PolyBound (pins rs) ∧ PolyBound (requestLimit rs):=by
  have r:PolyBound rs.at_:=⟨_,_,fun _=>le_rfl⟩
  have m:PolyBound (shortWidth rs):=by
    unfold shortWidth Registers.M Registers.height Registers.coordinate
    repeat' first|exact r|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.mul|apply PolyBound.add
  have dim:PolyBound (pins rs):=by
    unfold pins Responses.arity
    repeat' first|exact r|exact m|apply PolyBound.constant|apply PolyBound.mul|apply PolyBound.add
  refine ⟨dim,?_⟩
  unfold requestLimit
  repeat' first|exact r|exact m|exact dim|apply PolyBound.constant|apply PolyBound.mul|apply PolyBound.add

theorem supplied (collapse:smallCircuits) (rs:Polynomial):∃ts:Polynomial,∀(n Q:ℕ) (J:CNFPad.Job),
    let R:=rs.at_ n;let M:=Registers.M R Q
    J.n≤(CNFPad.raw J).length→(CNFPad.raw J).length≤R→
      ∃C:Circuit (Fin (Responses.arity R M)),(ExplicitFile.word C).length≤ts.at_ (n+Q) ∧
        ∀a:Responses.Argument R M,C.eval a.pins=WordBits.digit M (total (Compact.expr J) a.pre a.k) a.b:=by
  obtain ⟨P,boards⟩:=Responses.honest_board collapse
  have c:=costs rs
  let gateCap:=fun t=>P.at_ (requestLimit rs t)
  have gateBill:PolyBound gateCap:=PolyBound.mul (PolyBound.constant _) (PolyBound.pow
    (PolyBound.add c.2 (PolyBound.constant _)) _)
  obtain ⟨ts,price⟩:=Deployment.word_budget (pins rs) gateCap c.1 gateBill
  refine ⟨ts,?_⟩;intro n Q J
  dsimp only
  intro bounded small
  let R:=rs.at_ n;let M:=Registers.M R Q;let t:=n+Q
  let base:Responses.Base:=⟨J,R,M,Nat.succ_pos _,bounded,bounded.trans small⟩
  obtain ⟨C,fee,correct⟩:=boards base
  have r:R≤rs.at_ t:=mono rs (Nat.le_add_right _ _)
  have m:M≤shortWidth rs t:=width_le r (Nat.le_add_left _ _)
  have dim:Responses.arity R M≤pins rs t:=arity_le r m
  have raw:(CNFPad.raw J).length≤rs.at_ t:=small.trans r
  have head:(Responses.header base).length+Responses.arity R M≤requestLimit rs t:=by
    simp only [Responses.header,base,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,
      List.length_nil,Nat.add_zero,requestLimit]
    omega
  exact ⟨C,price t C dim (fee.trans (mono P head)),correct⟩

end Paper7.WilliamsIKW.Transcript.TruthBudget
#print axioms Paper7.WilliamsIKW.Transcript.TruthBudget.supplied
