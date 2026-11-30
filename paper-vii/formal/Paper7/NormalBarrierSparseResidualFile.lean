import Paper7.NormalBarrierSparseResidualScan
import Paper7.NativeDfsReplayFile
import Paper7.BackdoorPhysicalOrdinaryReturn
import Paper7.BackdoorPhysicalCountRoundMaps

noncomputable section
namespace Paper7.NormalBarrier.SparseResidual
open LowWeight CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.BackdoorCount WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CapacityPatternsFinite (volume)
def inputLength:Term 4:=
  let S:Term 4:=.var 0;let W:Term 4:=.var 1;let R:Term 4:=.var 2
  ((S.plus W).plus W).plus (R.times W)
def request (C:Circuit (Fin w)) (Z O:Finset (Fin w)) (n d:ℕ) (f:ℕ→Finset (Fin w)):Input:=
  RawFamily.binarySource (by decide:4≤252) (dims C n d) (file C Z O n f)

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{w} (C:Circuit (Fin w)) (Z O:Finset (Fin w)) (n d:ℕ) (f:ℕ→Finset (Fin w)),
    let x:=request C Z O n d f;let space:=K*(x.1+1)^e
    ∃u,u≤volume w d*space ∧ NativeDfsControl.FileCall.Returns D o x (Fields.word [testValue C Z O n d f]) u space:=by
  let one:Term 4:=.constant 1
  obtain ⟨P,a,A,e,run_⟩:=NativeDfsReplayExport.standard (by decide:4≤252) [false,false] program inputLength one one
  let E:=NativeDfsReplayExport.engine program one one
  refine ⟨LeafPorts.binary E P a,LeafPorts.output E P a,2*A,e,?_⟩
  intro w C Z O n d f
  let x:=request C Z O n d f;let v:=dims C n d;let B:=volume w d;let g:=testValue C Z O n d f
  let room:=A*(x.1+1)^e;let m:=init C Z O n f
  let old:=QuadraticVerifier.RankReduction.Physical.Walsh.Replay.iterateRows (program.rows v) m
  have len:(file C Z O n f).length=inputLength.eval v:=by rw [file_size];change _=(((Term.var 0:Term 4).eval v+(Term.var 1:Term 4).eval v)+(Term.var 1:Term 4).eval v)+((Term.var 2:Term 4).times (.var 1)).eval v;rw [Term.times_value];rfl
  obtain ⟨more,stop,value⟩:=scanned C Z O n d f
  have pos:0<B:=(positive w d).trans_eq (visits w d)
  have idx:B-1+1=B:=by omega
  have done_:old (B-1+1) 0=true:=by rw [idx];exact stop
  obtain ⟨u,fee,out⟩:=run_ v (file C Z O n f) (B-1) len rfl more done_
  change NativeDfsReplayExport.Saved program one one P a x u room (view (old (B-1+1)) 1 1) at out
  have result:view (old (B-1+1)) 1 1=[g]:=by rw [idx];exact congrArg (·::[]) value
  rw [result] at out
  have converted:=LeafPorts.converted E P a x u room [g] out
  have widen:2*room=(2*A)*(x.1+1)^e:=(Nat.mul_assoc ..).symm
  have price:u≤B*(2*room):=fee.trans ((Nat.mul_le_mul_right room (by omega : B-1+2≤B*2)).trans_eq (Nat.mul_assoc ..))
  rw [widen] at price
  exact ⟨u,price,Branches.State.wider ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_eq widen) converted⟩

end Paper7.NormalBarrier.SparseResidual
#print axioms Paper7.NormalBarrier.SparseResidual.ordinary

