import Paper7.NormalBarrierSparseCountScan
import Paper7.NativeDfsReplayFile
import Paper7.BackdoorPhysicalOrdinaryReturn
import Paper7.NativeDfsFileCallback

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open SparseRecognition (Support)
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsControl
def request (ts:List (Support w)):=RawFamily.binarySource (by decide:2≤252) (vars w ts.length) (SparseLearner.masks ts)
theorem request_length (ts:List (Support w)):(request ts).1=(w+ts.length+ts.length*w+1)*8:=by
  change (RawFamily.file (vars w ts.length) (SparseLearner.masks ts)).length*8=_
  simp only [RawFamily.file,RawFamily.header,List.length_append,List.length_replicate,List.length_nil,List.length_map,
    List.length_singleton,SparseLearner.masks_size]
  change (0+w+ts.length+ts.length*w+1)*8=_;rw [Nat.zero_add]
def result (ts:List (Support w)):=encode (w+1) ((running ts (2^ts.length):ℤ):Word (w+1))
theorem frame_at (ts:List (Support w)) (j:ℕ) (bound:j≤2^ts.length):Frame ts j (history ts j):=by
  induction j with
  | zero=>exact initial ts
  | succ i ih=>exact (tick ts i (history ts i) (ih (by omega)) (by omega)).1
theorem endflag (ts:List (Support w)) (j:ℕ) (lt:j<2^ts.length):(history ts (j+1)) 0=decide (j+1=2^ts.length):=
  (tick ts j (history ts j) (frame_at ts j lt.le) lt).2

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{w} (ts:List (Support w)),
    let x:=request ts;let P:=K*(x.1+1)^e
    ∃u≤2^ts.length*P,FileCall.Returns D o x (Fields.word (result ts)) u P:=by
  obtain ⟨P,a,A,f,body⟩:=NativeDfsReplayExport.standard (by decide:2≤252) [false] step payload acc bits
  let E:=NativeDfsReplayExport.engine step acc bits
  refine ⟨QuadraticVerifier.BackdoorCount.LeafPorts.binary E P a,QuadraticVerifier.BackdoorCount.LeafPorts.output E P a,2*A,f,?_⟩
  intro w ts;let v:=vars w ts.length;let x:=request ts;let room:=A*(x.1+1)^f;let N:=2^ts.length
  have l:(SparseLearner.masks ts).length=payload.eval v:=by
    rw [SparseLearner.masks_size,payload,Term.times_value];change ts.length*w=w*ts.length;exact Nat.mul_comm ..
  have positive:0<N:=by dsimp [N];positivity
  have eq:N-1+1=N:=by omega
  have again (j:ℕ) (hj:j<N-1):(history ts (j+1)) 0=false:=by
    rw [endflag ts j (by change j<N;omega)];exact decide_eq_false (by change ¬j+1=N;omega)
  have stop:(history ts (N-1+1)) 0=true:=by
    rw [endflag ts _ (by change N-1<N;omega)];exact decide_eq_true eq
  obtain ⟨u,fee,answer⟩:=body v (SparseLearner.masks ts) (N-1) l rfl again stop
  change NativeDfsReplayExport.Saved step acc bits P a x u room (view (history ts (N-1+1)) (acc.eval v) (bits.eval v)) at answer
  have loc:=located w ts.length
  have out:view (history ts (N-1+1)) (acc.eval v) (bits.eval v)=result ts:=by
    rw [eq,loc.2.1,loc.2.2.1];exact (frame_at ts N le_rfl).sum_
  rw [out] at answer
  have spool:=QuadraticVerifier.BackdoorCount.LeafPorts.converted E P a x u room (result ts) answer
  have wide:2*room=(2*A)*(x.1+1)^f:=(Nat.mul_assoc ..).symm
  have charge:u≤N*(2*room):=fee.trans ((Nat.mul_le_mul_right room (by omega:N-1+2≤N*2)).trans_eq (Nat.mul_assoc ..))
  rw [wide] at charge
  exact ⟨u,charge,Files.space_mono spool ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_eq wide)⟩

end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.ordinary
