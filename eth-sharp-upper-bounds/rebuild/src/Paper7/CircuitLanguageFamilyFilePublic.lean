import Paper7.CircuitLanguageFamilyFileHome
import Paper7.CircuitLanguageFamilyFileEmission

/-! The public parameters are genuine finite unary tapes. After the
complete selected file is emitted, mark its occupancy on a private
track and return its physical head to zero, also for an empty file. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyFile
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter Relativized

def ordinary (F : Family k) (s : Selection k):=TrackPairs.machine (b:=4) (FamilyDecision.hardware (text F s))
def media (F : Family k) (s : Selection k) (v : Fin k→ℕ) (m : ℤ→Bool):=TrackPairs.media (b:=4) (FamilyDecision.boot (text F s) v m)
def track (F : Family k) (s : Selection k):=TrackPairs.index (FamilyDecision.slot (text F s) 4) (0:Fin 4)
def control (F : Family k) (s : Selection k):=(media F s (fun _=>0) (fun _=>false)).register
def machine (F : Family k) (s : Selection k):=Home.physical (ordinary F s) (track F s) (control F s)
def boot (F : Family k) (s : Selection k) (v : Fin k→ℕ) (m : ℤ→Bool):=Home.initial (media F s v m) (track F s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem measured (F : Family k) (s : Selection k):∃C e : ℕ,∀(v : Fin k→ℕ) (N : ℕ),(∀i,v i≤N)→∀m : ℤ→Bool,
    ∃t,t≤C*(N+1)^e ∧ let R:=run (machine F s) (boot F s v m) t;let out:=Home.port (track F s)
      (machine F s).table.get (code (read R))=none ∧ R.head out=0 ∧
        ∀z b,R.tape out z b=RawWriter.sourceCell (Fields.word (result F s v m)) z b:=by
  obtain ⟨C,e,works⟩:=physical F s
  refine ⟨2*C+6,e,?_⟩;intro v N bound m
  obtain ⟨u,hu,head,bits,halt⟩:=works v N bound m
  let P:=text F s
  let A:=media F s v m
  let M:=ordinary F s
  let out:=track F s
  let xs:=result F s v m
  let D:=run M A u
  let U:=run (FamilyDecision.hardware P) (FamilyDecision.boot P v m) u
  have sim:D=TrackPairs.media (b:=4) U:=TrackPairs.run_exact ..
  have stop:M.table.get (code (read D))=none:=by rw [sim];exact (TrackPairs.stopped _ _).mpr halt
  have at0 : A.head out=0:=by
    change (FamilyDecision.boot P v m).head (TrackPairs.coordinates (track F s)).1=_
    rw [track,TrackPairs.coordinates_index,FamilyDecision.seed_heads]
  have end_:D.head out=xs.length:=by
    rw [sim];change U.head (TrackPairs.coordinates (track F s)).1=_
    rw [track,TrackPairs.coordinates_index];exact head
  have good:∀i : Fin xs.length,D.tape out i.val 0=xs.get i:=by
    intro i;rw [sim];change U.tape (TrackPairs.coordinates (track F s)).1 i.val (TrackPairs.index (TrackPairs.coordinates (track F s)).2 (0:Fin 2))=_
    rw [track,TrackPairs.coordinates_index];change U.tape _ i.val (TrackPairs.index (0:Fin 4) (0:Fin 2))=_
    rw [show TrackPairs.index (0:Fin 4) (0:Fin 2)=(0:Fin 8) by decide];exact bits i
  have reached:=(reach M A u out).2;change D.head out≤A.head out+(u:ℤ) at reached
  rw [end_,at0] at reached
  obtain ⟨t,ht,stopped,position,file_⟩:=Home.executed M A out xs u at0 stop end_ good
  have positive : 0<(N+1)^e:=pow_pos (by omega) _
  refine ⟨t,?_,stopped,position,file_⟩
  rw [Nat.add_mul,Nat.mul_assoc];omega

end Paper7.CircuitLanguages.Preparation.FamilyFile
#print axioms Paper7.CircuitLanguages.Preparation.FamilyFile.measured

