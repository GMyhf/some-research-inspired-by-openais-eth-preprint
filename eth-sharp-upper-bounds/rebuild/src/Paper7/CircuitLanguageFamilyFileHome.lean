import Paper7.CircuitLanguageFamilyFileLayer
import Paper7.CircuitLanguageFamilyFileScan

/-! Any ordinary machine which ends just after the meaningful output
bits acquires an ordinary two-track, length-delimited, rewound output.
The prelude and postlude require at most output length plus six steps. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyFile.Home
open WordSimulation.MultiTape Relativized

def front (M : Machine q k 2) (out : Fin k) (ctrl : Fin q→Bool):=Sequential.machine (worker true out) (hosted M) ctrl
def core (M : Machine q k 2) (out : Fin k) (ctrl : Fin q→Bool):=Sequential.machine (front M out ctrl) (worker false out) (glyph .first)
def source (C : Config q k 2) (out : Fin k):=
  Sequential.leftState (glyph .first) (Sequential.leftState C.register (frame C out .first 0 zeroes))
def physical (M : Machine q k 2) (out : Fin k) (ctrl : Fin q→Bool):=TrackPairs.machine (b:=2) (core M out ctrl)
def port (out : Fin k):=TrackPairs.index out (1:Fin 2)
def initial (C : Config q k 2) (out : Fin k):=TrackPairs.media (b:=2) (source C out)

theorem executed (M : Machine q k 2) (C : Config q k 2) (out : Fin k) (xs : List Bool) (u : ℕ)
    (at0 : C.head out=0) (halt : M.table.get (code (read (run M C u)))=none)
    (head : (run M C u).head out=xs.length) (bits : ∀i : Fin xs.length,(run M C u).tape out i.val 0=xs.get i):
    ∃t,t≤u+xs.length+6 ∧ let R:=run (physical M out C.register) (initial C out) t
      (physical M out C.register).table.get (code (read R))=none ∧ R.head (port out)=0 ∧
        ∀z b,R.tape (port out) z b=RawWriter.sourceCell (Fields.word xs) z b:=by
  let S:=frame C out .first 0 zeroes
  let A:=frame C out .done 0 marked
  let D:=run M C u
  let B:=layer out D marked
  have first_:run (worker true out) S 2=A:=prepare ..
  have aStop:(worker true out).table.get (code (read (run (worker true out) S 2)))=none:=by rw [first_];exact stopped ..
  have hand:Sequential.transfer C.register (run (worker true out) S 2)=layer out C marked:=by rw [first_];exact enter C out marked .done 0 at0
  obtain ⟨r,hr,midStop,mid⟩:=Sequential.joined (worker true out) (hosted M) C.register C.register S 2 u (layer out C marked) B
    aStop hand (run_layer ..) ((layer_stopped M D out marked).mpr halt)
  let U:=Sequential.leftState C.register S
  let T:=frame D out .first xs.length marked
  let W:=frame D out .done 0 (clean xs)
  have meet:Sequential.transfer (glyph .first) (run (front M out C.register) U r)=T:=by
    rw [show run (front M out C.register) U r=Sequential.rightState (run (worker true out) S 2).register B from mid]
    exact leave D out marked .first xs.length head
  obtain ⟨t,ht,allStop,allDone⟩:=Sequential.joined (front M out C.register) (worker false out) (glyph .first) (glyph .first)
    U r (xs.length+2) T W midStop meet (finish D out xs bits) (stopped ..)
  let end_:=run (core M out C.register) (source C out) t
  have full : end_=Sequential.rightState (run (front M out C.register) U r).register W:=allDone
  have sim:run (physical M out C.register) (initial C out) t=TrackPairs.media (b:=2) end_:=TrackPairs.run_exact ..
  refine ⟨t,by omega,?_,?_,?_⟩
  · rw [sim];exact (TrackPairs.stopped _ _).mpr allStop
  · rw [sim,full];change (frame D out .done 0 (clean xs)).head (TrackPairs.coordinates (port out)).1=0
    simp [port,frame]
  · intro z b;rw [sim,full]
    change medium out D (clean xs) (TrackPairs.coordinates (port out)).1 z (TrackPairs.index (TrackPairs.coordinates (port out)).2 b)=_
    rw [port,TrackPairs.coordinates_index];fin_cases b
    · change medium out D (clean xs) out z (TrackPairs.index (1:Fin 2) (0:Fin 2))=clean xs z 0
      rw [show TrackPairs.index (1:Fin 2) (0:Fin 2)=(2:Fin 4) by decide];simp [medium,clean]
    · change medium out D (clean xs) out z (TrackPairs.index (1:Fin 2) (1:Fin 2))=clean xs z 1
      rw [show TrackPairs.index (1:Fin 2) (1:Fin 2)=(3:Fin 4) by decide];simp [medium,clean]

end Paper7.CircuitLanguages.Preparation.FamilyFile.Home
#print axioms Paper7.CircuitLanguages.Preparation.FamilyFile.Home.executed


