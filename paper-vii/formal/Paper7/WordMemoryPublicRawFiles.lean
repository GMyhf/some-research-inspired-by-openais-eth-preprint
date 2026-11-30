import Paper7.WordMemoryPublicWitnessMachine
import Paper7.CircuitLanguageFamilyFileTransducer

/-! A fixed sequence of addressed reads and Boolean blocks becomes a
standard reusable finite file transducer from the original single word.
The ordinary prelude computes the length and copies all raw bits. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Raw
open MultiTape CounterCode.Stmt.Emitter RecordSource ReductionLanguages
open CircuitLanguages CircuitLanguages.Preparation

def original (A : Source 1) (x : ReductionLanguages.Input):=
  (result (A.chunks (fun _=>x.1)) (Streaming.sym false (Fields.bits x))).2
def unframed (A : Source 1):Decider:=
  ⟨_,_,TrackPairs.machine (b:=4) (FamilyDecision.staged A.printer),FamilyDecision.stageCtrl A.printer,0⟩
def rawPort (A : Source 1):Fin (unframed A).k:=
  TrackPairs.index (FamilyDecision.slot A.printer 4) (0:Fin 4)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem raw (A : Source 1):∃C e : ℕ,FamilyFile.EmitsWithin (unframed A) (rawPort A)
    (original A) (fun n=>C*(n+1)^e):=by
  let P:=A.printer
  obtain ⟨C,e,executed⟩:=A.physical
  refine ⟨C+5,max 1 e,?_⟩;intro x
  let m:=TrackLoad.valbit x
  let v:Fin 1→ℕ:=fun _=>x.1
  have eq:m=Streaming.sym false (Fields.bits x):=funext (TrackLoad.list_value x)
  obtain ⟨u,hu,_,head,bits,halt⟩:=executed v x.1 (fun _=>le_rfl) m
  let S:=FamilyDecision.source P x
  let load_:=run (FamilyDecision.loader P) S (2*x.1+3)
  have copy : load_=FamilyDecision.dest P x:=TrackLoad.full _ _ (FamilyDecision.separate P) x
  have firstStop : (FamilyDecision.loader P).table.get (code (read load_))=none:=by rw [copy];exact TrackLoad.finished ..
  have ready : Sequential.transfer (FamilyDecision.controller P) load_=FamilyDecision.boot P v m:=copy ▸ FamilyDecision.loaded P x
  let T:=run (FamilyDecision.hardware P) (FamilyDecision.boot P v m) u
  obtain ⟨r,hr,finished,done_⟩:=Sequential.joined (FamilyDecision.loader P) (FamilyDecision.hardware P)
    (FamilyDecision.controller P) (FamilyDecision.controller P) S (2*x.1+3) u (FamilyDecision.boot P v m) T firstStop ready rfl halt
  let end_:=run (FamilyDecision.staged P) (FamilyDecision.start P x) r
  have start_:FamilyDecision.start P x=TrackPairs.raw (b:=4) (FamilyDecision.stageCtrl P) x:=by
    rw [FamilyDecision.start,FamilyDecision.raw_source];rfl
  have start2 : (unframed A).initial x=TrackPairs.media (b:=4) (FamilyDecision.start P x):=by
    rw [start_];exact TrackPairs.initial (b:=4) _ _ _ x
  have sim:run (unframed A).machine ((unframed A).initial x) r=TrackPairs.media (b:=4) end_:=by
    rw [start2];exact TrackPairs.run_exact ..
  have word : (result (A.chunks v) m).2=original A x:=by rw [eq];rfl
  have scale : x.1+1≤(x.1+1)^max 1 e:=by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<x.1+1) (Nat.le_max_left 1 e)
  have work:=Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega : 0<x.1+1) (Nat.le_max_right 1 e))
  refine ⟨r,?_,?_,?_,?_⟩
  · change r≤(C+5)*(x.1+1)^max 1 e;rw [Nat.add_mul];omega
  · change (unframed A).machine.table.get (code (read (run _ _ r)))=none
    rw [sim];exact (TrackPairs.stopped _ _).mpr finished
  · rw [sim,←word];change end_.head (TrackPairs.coordinates (rawPort A)).1=_
    rw [rawPort,TrackPairs.coordinates_index]
    exact (congrArg (fun c=>Config.head c (FamilyDecision.slot P 4)) done_).trans head
  · rw [sim,←word];intro i
    change end_.tape (TrackPairs.coordinates (rawPort A)).1 i.val (TrackPairs.index (TrackPairs.coordinates (rawPort A)).2 (0:Fin 2))=_
    rw [rawPort,TrackPairs.coordinates_index,show TrackPairs.index (0:Fin 4) (0:Fin 2)=(0:Fin 8) by decide]
    exact (congrArg (fun c=>Config.tape c (FamilyDecision.slot P 4) i.val 0) done_).trans (bits i)

def machine (A : Source 1):=FamilyFile.Home.decider (unframed A) (rawPort A)
def port (A:Source 1):Fin (machine A).k:=FamilyFile.Home.port (rawPort A)
theorem files (A:Source 1):∃C e : ℕ,PrintsWithin (machine A) (port A)
    (fun x=>Fields.word (original A x)) (fun n=>C*(n+1)^e):=by
  obtain ⟨C,e,emitted⟩:=raw A
  have work:=FamilyFile.Home.converts (unframed A) (rawPort A) (original A) (fun n=>C*(n+1)^e) emitted
  refine ⟨2*C+6,e,?_⟩;intro x;obtain ⟨t,h,stop,head,bytes⟩:=work x
  change t≤2*(C*(x.1+1)^e)+6 at h
  have pos:0<(x.1+1)^e:=pow_pos (by omega) _
  exact ⟨t,by change t≤(2*C+6)*(x.1+1)^e;rw [Nat.add_mul,Nat.mul_assoc];omega,stop,head,bytes⟩

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Raw
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Raw.files
