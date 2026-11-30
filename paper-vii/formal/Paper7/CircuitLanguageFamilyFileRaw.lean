import Paper7.CircuitLanguageFamilyFileEmission
import Paper7.CircuitLanguageTrackDecision

/-! The selected output file is produced from the one original binary
input. Its length is the true end head, including when that length is
zero. The physical loader, producer and interpreter share their tapes. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyFile
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter RecordSource ReductionLanguages

def original (F : Family 1) (s : Selection 1) (x : Input):=
  result F s (fun _=>x.1) (Streaming.sym false (Fields.bits x))
def unframed (F : Family 1) (s : Selection 1):Decider:=
  let P:=text F s
  ⟨_,_,TrackPairs.machine (b:=4) (FamilyDecision.staged P),FamilyDecision.stageCtrl P,0⟩
def rawPort (F : Family 1) (s : Selection 1):Fin (unframed F s).k:=
  TrackPairs.index (FamilyDecision.slot (text F s) 4) (0:Fin 4)
def EmitsWithin (D : Decider) (out : Fin D.k) (f : Input→List Bool) (P : ℕ→ℕ):Prop:=
  ∀x,∃t≤P x.1,let R:=run D.machine (D.initial x) t
    D.stopped R ∧ R.head out=(f x).length ∧ ∀i : Fin (f x).length,R.tape out i.val 0=(f x).get i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem raw (F : Family 1) (s : Selection 1):∃C e : ℕ,EmitsWithin (unframed F s) (rawPort F s)
    (original F s) (fun n=>C*(n+1)^e):=by
  let P:=text F s
  obtain ⟨C,e,executed⟩:=physical F s
  refine ⟨C+5,max 1 e,?_⟩;intro x
  let m:=TrackLoad.valbit x
  let v:Fin 1→ℕ:=fun _=>x.1
  have eq:m=Streaming.sym false (Fields.bits x):=funext (TrackLoad.list_value x)
  obtain ⟨u,hu,head,bits,halt⟩:=executed v x.1 (fun _=>le_rfl) m
  let S:=FamilyDecision.source P x
  let A:=run (FamilyDecision.loader P) S (2*x.1+3)
  have copy : A=FamilyDecision.dest P x:=TrackLoad.full _ _ (FamilyDecision.separate P) x
  have firstStop : (FamilyDecision.loader P).table.get (code (read A))=none:=by rw [copy];exact TrackLoad.finished ..
  have ready : Sequential.transfer (FamilyDecision.controller P) A=FamilyDecision.boot P v m:=copy ▸ FamilyDecision.loaded P x
  let T:=run (FamilyDecision.hardware P) (FamilyDecision.boot P v m) u
  obtain ⟨r,hr,finished,done_⟩:=Sequential.joined (FamilyDecision.loader P) (FamilyDecision.hardware P)
    (FamilyDecision.controller P) (FamilyDecision.controller P) S (2*x.1+3) u (FamilyDecision.boot P v m) T firstStop ready rfl halt
  let end_:=run (FamilyDecision.staged P) (FamilyDecision.start P x) r
  have start_:FamilyDecision.start P x=TrackPairs.raw (b:=4) (FamilyDecision.stageCtrl P) x:=by
    rw [FamilyDecision.start,FamilyDecision.raw_source];rfl
  have start2 : (unframed F s).initial x=TrackPairs.media (b:=4) (FamilyDecision.start P x):=by
    rw [start_];exact TrackPairs.initial (b:=4) _ _ _ x
  have sim:run (unframed F s).machine ((unframed F s).initial x) r=TrackPairs.media (b:=4) end_:=by
    rw [start2];exact TrackPairs.run_exact ..
  have word : result F s v m=original F s x:=by rw [eq];rfl
  have scale : x.1+1≤(x.1+1)^max 1 e:=by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<x.1+1) (Nat.le_max_left 1 e)
  have work:=Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega : 0<x.1+1) (Nat.le_max_right 1 e))
  refine ⟨r,?_,?_,?_,?_⟩
  · change r≤(C+5)*(x.1+1)^max 1 e;rw [Nat.add_mul];omega
  · change (unframed F s).machine.table.get (code (read (run _ _ r)))=none
    rw [sim];exact (TrackPairs.stopped _ _).mpr finished
  · rw [sim,←word];change end_.head (TrackPairs.coordinates (rawPort F s)).1=_
    rw [rawPort,TrackPairs.coordinates_index]
    exact (congrArg (fun c=>Config.head c (FamilyDecision.slot P 4)) done_).trans head
  · rw [sim,←word];intro i
    change end_.tape (TrackPairs.coordinates (rawPort F s)).1 i.val (TrackPairs.index (TrackPairs.coordinates (rawPort F s)).2 (0:Fin 2))=_
    rw [rawPort,TrackPairs.coordinates_index,show TrackPairs.index (0:Fin 4) (0:Fin 2)=(0:Fin 8) by decide]
    exact (congrArg (fun c=>Config.tape c (FamilyDecision.slot P 4) i.val 0) done_).trans (bits i)

end Paper7.CircuitLanguages.Preparation.FamilyFile
#print axioms Paper7.CircuitLanguages.Preparation.FamilyFile.raw
