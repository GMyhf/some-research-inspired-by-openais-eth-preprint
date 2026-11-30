import Paper7.QuadraticVerifierPhysicalReplayBank
import Paper7.QuadraticVerifierPhysicalReplayComposition

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape Interpreter RecordSource StreamCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
theorem attached (G : Machine q (k+1) 8) (C : Config q (k+1) 8) (rs : List Row) (m : ℤ→Bool) (u p : ℕ)
    (origin_:∀i,C.head i=0) (end_:(run G C u).head (Fin.last k)=(text rs).length)
    (bytes:∀z j,(run G C u).tape (Fin.last k) z (Fin.castSucc j)=Printer.symbol (source rs z) j)
    (stopped_:G.table[code (read (run G C u))]=none) (init:m 0=false) (more:∀j<p,iterateRows rs m (j+1) 0=false)
    (stop:iterateRows rs m (p+1) 0=true):
    ∃t,t≤u+1+(p+2)*(3*(text rs).length+2) ∧ Contained (physical G) (boot C m) t (u+1+(u+2*cycleCost rs)) ∧
    let D:=run (physical G) (boot C m) t
    (physical G).table.get (code (read D))=none ∧ D.head ((rear k).slot 1)=0 ∧ ∀z,D.tape ((rear k).slot 1) z 0=iterateRows rs m (p+1) z:=by
  let P:=run G C u;let I:=seed C m;let mid:=seed P m;let X:=Sequential.transfer dispatch mid
  let z:=(text rs).length+2+(p*cycleCost rs+ticks rs);let D:=run (right k) X z
  have emitted:run (left G) I u=mid:=Placement.run_fill .. 
  have hold:(left G).table[code (read (run (left G) I u))]=none:=by
    rw [emitted];apply (Placement.stopped_exact (front k) allTracks G mid).2
    rw [show Placement.restrict (front k) allTracks mid=P from Placement.restrict_fill ..];exact stopped_
  have linked:Placement.restrict (rear k) low X=deposit rs m:=handoff P rs m end_ bytes
  obtain ⟨time_,space_,endR,homeR,memory⟩:=file_loop rs m p init more stop
  have localEnd:Placement.restrict (rear k) low D=run hardware (deposit rs m) z:=
    (Placement.run_exact (rear k) low hardware X z).trans (congrArg (fun s=>run hardware s z) linked)
  have haltR:(right k).table.get (code (read D))=none:=by apply (Placement.stopped_exact (rear k) low hardware D).2;rw [localEnd];exact endR
  have initial:∀i,I.head i=0:=by
    intro i
    change ((front k).lookup i).elim 0 C.head=0
    cases (front k).lookup i <;>simp [origin_]
  have bound:∀i,-(u:ℤ)≤X.head i ∧ X.head i≤(u:ℤ):=by
    intro i;have lim:=reach (left G) I u i;rw [initial,emitted,zero_sub,zero_add] at lim;exact lim
  have rightBudget:Contained (right k) X z (u+2*cycleCost rs):=placed_space (rear k) low hardware X z u _ bound (by rw [linked];exact space_)
  have usable:Contained (right k) (Sequential.transfer dispatch (run (left G) I u)) z (u+2*cycleCost rs):=by rw [emitted];exact rightBudget
  obtain ⟨t,fee,space,finish⟩:=composed (left G) (right k) dispatch dispatch I u z _ initial hold usable
  rw [emitted] at finish
  change run (physical G) (boot C m) t=Sequential.rightState mid.register D at finish
  have stop_: (physical G).table.get (code (read (run (physical G) (boot C m) t)))=none:=by
    rw [finish];exact (Sequential.right_stopped (left G) (right k) dispatch mid.register D).mpr haltR
  have output:D.head ((rear k).slot 1)=(run hardware (deposit rs m) z).head 1:=congrArg (fun s=>s.head 1) localEnd
  have data (i : ℤ):D.tape ((rear k).slot 1) i 0=(run hardware (deposit rs m) z).tape 1 i 0:=congrArg (fun s=>s.tape 1 i 0) localEnd
  refine ⟨t,by omega,space,stop_,?_,?_⟩
  · rw [finish];exact output.trans homeR
  · intro j;rw [finish];exact (data j).trans (memory j)

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.attached

