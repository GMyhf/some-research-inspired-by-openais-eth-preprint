import Paper7.NativeBarrierHardPinBinaryFile
import Paper7.NativeBarrierHardPinMutable
import Paper7.NativeBarrierHardPinRoster
import Paper7.NativeBarrierHardPinFlat
import Paper7.NativeBarrierHardPinInstances

namespace Paper7.NativeHardPins.Physical
open CircuitEncoding

def liveJob (w g:ℕ) (ps:Pins w) (gs:List RAM.Gate) (out:ℕ):Choices.Scan×RAM.Bank:=
  let t:=prepare w g ps gs out;let Q:=Choices.missing ps
  let r:=Choices.traverse (Q.length+1) (leaf w gs t.1) Q (Choices.seed ps)
  (⟨r.1.result,t.2+8*w+5+r.1.steps,r.1.leaves⟩,r.2)
theorem actual (w g:ℕ) (ps:Pins w) (gs:List RAM.Gate) (out:ℕ):
    liveJob w g ps gs out=(job w g ps gs out,Choices.seed ps):=by
  simp only [liveJob,Choices.executed,job]

theorem counted (c:Circuit (Fin w)) (ps:Pins w) {R:Type} [CommRing R]:
    let p:=liveJob w c.gates ps (RAM.code c.table) (RAM.address c.output)
    let S:=records c;let j:=(free ps).card;let Z:=count c ps
    BitStream.readLow (j+1) p.1.result=some (Z,[]) ∧ p.1.leaves=2^j ∧
      p.1.steps*wordWidth S≤2^j*(540000*S)*((S+2).log2+1) ∧
      (2:R)^Sparse.unused (Sparse.indexed (formula c ps))*NativeNetwork.contraction (network c ps)=(Z:R) ∧
      mainValue (R:=R) (formula c ps)=(Z:R):=by
  rw [actual];obtain ⟨output,visits,fit⟩:=job_value c ps
  dsimp only at output visits fit ⊢;rw [output,BitStream.low_inverse _ _ fit]
  exact ⟨rfl,visits,(job_cost c ps).2,NativeHardPins.original c ps,main c ps⟩

theorem address_room (S j:ℕ) (cap:j≤S):
    19000*S+4*(j+1)^2+20*(j+1)+200<2^wordWidth S:=by
  apply storage;have sq:(j+1)^2≤(S+2)^2:=Nat.pow_le_pow_left (by omega) _
  nlinarith [Nat.zero_le (S*S)]

theorem graph_footprint (c:Circuit (Fin w)) (ps:Pins w):
    let W:=wordWidth (records c);let S:=records c;let j:=(free ps).card
    (compiled c ps).2+Choices.stack (j+1) j+12*S+40<2^W:=by
  let S:=records c;let j:=(free ps).card
  have ms:=Choices.missing_le ps;rw [Choices.slots_size] at ms
  have jw:j≤w:=ms;have cap:j≤S:=by change _≤w+c.gates+1;omega
  have a:=Choices.stack_size (j+1) j;have p:(compiled c ps).2≤19000*S:=preparation c ps
  apply storage;have sq:(j+1)^2≤(S+2)^2:=Nat.pow_le_pow_left (by omega) _
  change (compiled c ps).2+Choices.stack (j+1) j+12*S+40≤_;nlinarith [Nat.zero_le (S*S)]

end Paper7.NativeHardPins.Physical
#print axioms Paper7.NativeHardPins.Physical.counted
#print axioms Paper7.NativeHardPins.Physical.graph_footprint

