import Paper7.CircuitLanguageTrackBoot
import Paper7.ReductionVerifierModel

/-! Every fixed row family on a raw binary input has a genuine
two-track polynomial-time decider. Length measurement, unary boot,
generating and interpreting all records, output and both transfers
are included in the clock on every raw word. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyDecision
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter RecordSource ReductionLanguages Interpreter

def accept {q k : ℕ} (_M : Machine q k 8):Fin (q+3+1):=Sequential.rightRef (2:Fin 3)
def decider (F : Family 1) : Decider:=
  let P:=text F
  ⟨_,_,TrackPairs.machine (b:=4) (hardwareAll P),control P,accept (staged P)⟩
def answer (F : Family 1) (x : Input):Bool:=
  rows 0 (Streaming.sym false (Fields.bits x)) (F.rows (fun _=>x.1)) 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem actual (F : Family 1) : ∃C e : ℕ,DecidesWithin (decider F) (fun x=>answer F x=true) (fun n=>C*(n+1)^e):=by
  let P:=text F
  obtain ⟨C,e,physical⟩:=physical_bit F
  refine ⟨C+8,max 1 e,?_⟩;intro x
  let m:=TrackLoad.valbit x
  let v:Fin 1→ℕ:=fun _=>x.1
  obtain ⟨u,hu,high,cell,halt⟩:=physical v x.1 (fun _=>le_rfl) m
  let wire:=slot P 4
  let localEnd:=MultiTape.run (hardware P) (boot P v m) u
  let S:=source P x
  let A:=MultiTape.run (loader P) S (2*x.1+3)
  have copy : A=dest P x:=TrackLoad.full _ _ (separate P) x
  have firstStop : (loader P).table.get (code (read A))=none:=by rw [copy];exact TrackLoad.finished .. 
  have ready : Sequential.transfer (controller P) A=boot P v m:=copy ▸ loaded P x
  obtain ⟨r,hr,stageStop,stageDone⟩:=Sequential.joined (loader P) (hardware P) (controller P) (controller P) S
    (2*x.1+3) u (boot P v m) localEnd firstStop ready rfl halt
  let B:=MultiTape.run (staged P) (start P x) r
  have near : B.head wire=1:=(congrArg (fun c=>Config.head c wire) stageDone).trans high
  have bit : B.tape wire 0 0=answer F x:=by
    have eq: m=Streaming.sym false (Fields.bits x):=funext (TrackLoad.list_value x)
    exact (congrArg (fun c=>Config.tape c wire 0 0) stageDone).trans (cell.trans (by rw [eq];rfl))
  let U:=Sequential.transfer Reader.entry B
  let final_:=MultiTape.run (Reader.machine wire) U 2
  obtain ⟨readout,lastStop⟩:=Reader.read_bit wire B near
  obtain ⟨t,ht,allStop,allDone⟩:=Sequential.joined (staged P) (Reader.machine wire) Reader.entry Reader.entry (start P x)
    r 2 U final_ stageStop rfl rfl lastStop
  let Cend:=MultiTape.run (hardwareAll P) (base P x) t
  have reg : Cend.register (accept (staged P))=answer F x:=by
    have e1:=congrArg (fun c=>Config.register c (accept (staged P))) allDone
    have e2 : (Sequential.rightState B.register final_).register (accept (staged P))=final_.register 2:=
      Sequential.registers_right .. 
    exact e1.trans (e2.trans (readout.trans bit))
  have start2 : (decider F).initial x=TrackPairs.media (b:=4) (base P x):=by
    rw [raw_base];exact TrackPairs.initial (b:=4) _ _ _ x
  have simulated : MultiTape.run (decider F).machine ((decider F).initial x) t=TrackPairs.media (b:=4) Cend:=by
    rw [start2];exact TrackPairs.run_exact .. 
  have scale : x.1+1≤(x.1+1)^max 1 e:=by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<x.1+1) (Nat.le_max_left 1 e)
  have work:=Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega : 0<x.1+1) (Nat.le_max_right 1 e))
  refine ⟨t,?_,?_,?_⟩
  · change t≤(C+8)*(x.1+1)^max 1 e
    rw [Nat.add_mul];omega
  · change (decider F).machine.table.get (code (read (MultiTape.run _ _ t)))=none
    rw [simulated];exact (TrackPairs.stopped _ _).mpr allStop
  · rw [simulated];exact (congrArg (fun b:Bool=>b=true) reg).to_iff

theorem verifier (F : Family 1) : ∃V : Verifier,∀x,Accepts V.decider x↔answer F x=true:=by
  obtain ⟨C,e,decides⟩:=actual F
  let D:=decider F
  have stopped : HaltsWithin D (fun n=>C*(n+1)^e):=by
    intro x;obtain ⟨t,h,s,_⟩:=decides x;exact ⟨t,h,s⟩
  refine ⟨⟨D,C,e,stopped⟩,?_⟩;intro x
  obtain ⟨t,_,s,bit⟩:=decides x
  constructor
  · rintro ⟨u,end_,accepts⟩;apply bit.mp;rw [terminal_equal D _ t u s end_];exact accepts
  · intro h;exact ⟨t,s,bit.mpr h⟩

end Paper7.CircuitLanguages.Preparation.FamilyDecision
#print axioms Paper7.CircuitLanguages.Preparation.FamilyDecision.actual
#print axioms Paper7.CircuitLanguages.Preparation.FamilyDecision.verifier


