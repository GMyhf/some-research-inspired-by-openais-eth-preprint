import Paper7.WordMultiTapeCounterReplay

/-! Two complete streams on one ordinary machine, with one genuine
rewind of the input tape between them. Both passes keep their real
register heads and append to the same physical output file. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
open Streaming Stmt

def first (r : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f : X→Stmt Z k):=
  Sequential.machine (stage r alpha out blank f) (rewind k alpha) seek

def both (r u : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f g : X→Stmt Z k):=
  Sequential.machine (first r alpha out blank f) (stage u alpha out blank g) (begin_ u)

def initial (r u : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f : X→Stmt Z k)
    (xs : List X) (s : Store Z k):=Sequential.leftState (begin_ u) (Sequential.leftState seek (snapshot r alpha out blank f xs 0 s))

theorem executed (r u : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f g : X→Stmt Z k)
    (fc : ∀x,(f x).size<2^r) (gc : ∀x,(g x).size<2^u) (xs : List X) {s m t : Store Z k}
    (measure : Pass f s xs n m) (generate : Pass g m xs h t) :
    ∃v,v≤n+xs.length+h+4 ∧ let R:=run (both r u alpha out blank f g) (initial r u alpha out blank f xs s) v
       let dest:=snapshot u alpha out blank g xs xs.length t
       R.head=dest.head ∧ R.tape=dest.tape ∧ (both r u alpha out blank f g).table.get (code (read R))=none := by
  let L:=stage r alpha out blank f
  let W:=rewind k alpha
  let R:=stage u alpha out blank g
  let LR:=first r alpha out blank f
  let src:=snapshot r alpha out blank f xs 0 s
  let measured:=snapshot r alpha out blank f xs xs.length m
  let seeked:=RewindWindow.frame measured (focus k) .done 0
  let loaded:=snapshot u alpha out blank g xs 0 m
  let dest:=snapshot u alpha out blank g xs xs.length t
  obtain ⟨i,hi,source,stop⟩:=complete r alpha out blank f fc xs measure
  change run L src i=measured at source
  obtain ⟨back,backStop⟩:=rewound r alpha out blank f xs m
  change run W (Sequential.transfer seek measured) (xs.length+2)=seeked at back
  have ended : W.table.get (code (read (run W (Sequential.transfer seek (run L src i)) (xs.length+2))))=none:=by simp only [source];exact backStop
  obtain ⟨j,hj,jStop,firstRun⟩:=Sequential.stopped_composition L W seek seek src i (xs.length+2) stop ended
  rw [source,back] at firstRun
  let left:=Sequential.leftState seek src
  let switch:=Sequential.rightState measured.register seeked
  change run LR left j=switch at firstRun
  have entry : Sequential.transfer (begin_ u) switch=loaded:=handoff r u alpha out blank f g xs m
  obtain ⟨v,hv,final_,stop_⟩:=complete u alpha out blank g gc xs generate
  change run R loaded v=dest at final_
  have lastStop : R.table.get (code (read (run R (Sequential.transfer (begin_ u) (run LR left j)) v)))=none:=by simp only [firstRun,entry];exact stop_
  obtain ⟨z,hz,halt,finished⟩:=Sequential.stopped_composition LR R (begin_ u) (begin_ u) left j v jStop lastStop
  rw [firstRun,entry,final_] at finished
  exact ⟨z,by omega,congrArg Config.head finished,congrArg Config.tape finished,halt⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay.executed
