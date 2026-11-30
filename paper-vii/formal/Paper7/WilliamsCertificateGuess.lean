import Paper7.WilliamsHierarchyOriginal

/-! Length-independent physical bit generation. The suffix is supplied by a
charged printer, while every bit of the prefix is actually chosen and written.
The validator need only terminate on the real marked files of this length. -/
namespace Paper7.WilliamsHierarchy.Pipeline
open WordSimulation.MultiTape Placement CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files
theorem wroteN (u:Pipeline) (C:Config q u.K 2) (x:Word) (T:ℕ) (ready:u.Ready C (medium x (tally T))) (bits:ℕ→Bool) (i:ℕ):
    ∃j≤2*T+2,u.inner.stream (Sequential.leftState (fun _=>false) (Sequential.transfer Guess.forward C)) bits i (j+1)=
      Sequential.rightState Guess.last (Sequential.transfer u.V.control (u.changed Guess.last C (medium x (clip bits i (T))))):=by
  let n:=2*T+2;let s:=u.changed Guess.forward C (medium x (tally T));let v:=clip bits i n;let w:=medium x (clip bits i T)
  have fill0:fill u.seat (Layout.refl 2) s (Guess.view Guess.forward 0 (medium x (tally T)))=s:=u.updated C _ _ _ _
  have choices:=Guess.complete x v T (clip_length ..)
  change Guess.device.travel (Guess.view Guess.forward 0 (medium x (tally T))) v=Guess.view Guess.last 0 (medium x (v.take T)) at choices
  have small:T≤n:=by unfold n;omega
  have short:v.take T=clip bits i T:=clip_take _ _ _ _ small
  have same:u.copier.stream s bits i n=u.changed Guess.last C w:=by
    change (Device.place u.seat Guess.device).travel s v=_
    conv_lhs=>rw [←fill0,Device.traveled,choices,short]
    exact u.updated C _ _ _ _
  have stop:((u.copier.table false).table[code (read (u.copier.stream s bits i n))])=none:=by
    rw [same,←u.updated C (medium x (tally T)) w Guess.forward Guess.last];exact (Device.fill_stop ..).mpr (Guess.stops _ _)
  obtain ⟨j,hj,go⟩:=u.copier.shift u.judge u.V.control (fun _=>false) s bits i n stop
  rw [same] at go
  refine ⟨j,hj,?_⟩;rw [←u.restore C (medium x (tally T)) Guess.forward ready];exact go
theorem runGuess (u:Pipeline) (x tail:Word) (T tp space:ℕ) (ret:FileCall.Returns u.P u.port (Fields.word x) (Fields.word (medium tail (tally T))) tp space)
    (Vtime:ℕ) (answer:Word→Bool) (verifies:∀v:Word,v.length=T→∃t≤Vtime,
       let C:=run u.V.machine (u.V.initial (Fields.word (medium tail v))) t
       u.V.stopped C ∧ C.register u.V.accept=answer v):
    ∃start≤tp+1,∀b:ℕ→Bool,∃t≤tp+1+(2*T+2+1)+Vtime,
      let C:=u.combined.observed (Fields.word x) (clip b 0 t)
      u.combined.halt C ∧ C.register u.combined.D.accept=answer (clip b start T):=by
  let C:=run u.E.machine (u.E.initial (Fields.word x)) tp
  obtain ⟨st,ready⟩:=u.prepared _ _ tp space ret
  obtain ⟨j,hj,switch⟩:=Device.deterministicShift u.E.machine u.inner u.innerStart (fun _=>false) (u.E.initial (Fields.word x)) tp st
  let s:=j+1;refine ⟨s,Nat.succ_le_succ hj,?_⟩;intro b
  let w:=medium tail (clip b s T)
  let H:=u.changed Guess.last C w
  obtain ⟨k,hk,g⟩:=u.wroteN C tail T ready b s
  obtain ⟨t,ht,stop,val⟩:=verifies (clip b s T) (clip_length ..)
  let i:=s+(k+1)
  let Z:=u.judge.stream (Sequential.transfer u.V.control H) b i t
  obtain ⟨stopped,readout⟩:=u.adjudicated H w (u.changed_ready C (medium tail (tally T)) w Guess.last ready) b i t stop
  let final:=Sequential.rightState C.register (Sequential.rightState Guess.last Z)
  have before:u.full.stream (u.combined.D.initial (Fields.word x)) b 0 s=
      Sequential.rightState C.register (Sequential.leftState (fun _=>false) (Sequential.transfer Guess.forward C)):=switch b 0
  have after_:u.full.stream (u.combined.D.initial (Fields.word x)) b 0 (i+t)=final:=by
    rw [show i+t=s+((k+1)+t) by dsimp [i];omega,Device.stream_add,before,Nat.zero_add]
    change u.full.travel _ (clip b s ((k+1)+t))=_
    rw [full,Device.right]
    change Sequential.rightState C.register (u.inner.stream _ b s ((k+1)+t))=_
    rw [Device.stream_add,g]
    change Sequential.rightState C.register (u.inner.travel _ (clip b i t))=_
    rw [inner,Device.right];rfl
  have timed:u.combined.observed (Fields.word x) (clip b 0 (i+t))=final:=by
    exact (u.full.program_travel u.initial u.accept _ _).trans after_
  refine ⟨i+t,by dsimp [i,s];omega,?_⟩;rw [timed]
  have halt_:(u.full.table false).table[code (read final)]=none:=(Device.stop_right ..).mpr ((Device.stop_right ..).mpr stopped)
  have eq_:final.register u.accept=Z.register u.V.accept:=(Sequential.registers_right ..).trans (Sequential.registers_right ..)
  exact ⟨halt_,eq_.trans (readout.trans val)⟩
end Paper7.WilliamsHierarchy.Pipeline
#print axioms Paper7.WilliamsHierarchy.Pipeline.runGuess
