import Paper7.WilliamsHierarchyHandoff
import Paper7.WilliamsHierarchyVerifier

namespace Paper7.WilliamsHierarchy.Pipeline
open WordSimulation.MultiTape Placement CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files
theorem guessed (u:Pipeline) (C:Config q u.K 2) (x:Word) (ready:u.Ready C (lead x)) (bits:ℕ→Bool) (i:ℕ):
    ∃j≤2*block x+2,u.inner.stream (Sequential.leftState (fun _=>false) (Sequential.transfer Guess.forward C)) bits i (j+1)=
      Sequential.rightState Guess.last (Sequential.transfer u.V.control (u.changed Guess.last C (medium x (clip bits i (block x))))):=by
  let T:=block x;let n:=2*T+2;let s:=u.changed Guess.forward C (lead x);let v:=clip bits i n;let w:=medium x (clip bits i T)
  have fill0:fill u.seat (Layout.refl 2) s (Guess.view Guess.forward 0 (lead x))=s:=u.updated C _ _ _ _
  have choices:=Guess.complete x v T (clip_length ..)
  change Guess.device.travel (Guess.view Guess.forward 0 (lead x)) v=Guess.view Guess.last 0 (medium x (v.take T)) at choices
  have small:T≤n:=by unfold n;omega
  have short:v.take T=clip bits i T:=clip_take _ _ _ _ small
  have same:u.copier.stream s bits i n=u.changed Guess.last C w:=by
    change (Device.place u.seat Guess.device).travel s v=_
    conv_lhs=>rw [←fill0,Device.traveled,choices,short]
    exact u.updated C _ _ _ _
  have stop:((u.copier.table false).table[code (read (u.copier.stream s bits i n))])=none:=by
    rw [same,←u.updated C (lead x) w Guess.forward Guess.last];exact (Device.fill_stop ..).mpr (Guess.stops _ _)
  obtain ⟨j,hj,go⟩:=u.copier.shift u.judge u.V.control (fun _=>false) s bits i n stop
  rw [same] at go
  refine ⟨j,hj,?_⟩;rw [←u.restore C (lead x) Guess.forward ready];exact go
theorem adjudicated (u:Pipeline) (C:Config 2 u.K 2) (w:Word) (r:u.Ready C w) (b:ℕ→Bool) (i t:ℕ)
    (stop:u.V.stopped (run u.V.machine (u.V.initial (Fields.word w)) t)):
    let S:=u.judge.stream (Sequential.transfer u.V.control C) b i t
    (u.judge.table false).table[code (read S)]=none ∧ S.register u.V.accept=(run u.V.machine (u.V.initial (Fields.word w)) t).register u.V.accept:=by
  dsimp only;let S:=u.judge.stream (Sequential.transfer u.V.control C) b i t
  have steps:S=run (machine (rightLayout u.port u.V.k) (Layout.refl 2) u.V.machine) (Sequential.transfer u.V.control C) t:=by
    change (Device.fixed _).travel _ (clip b i t)=_;rw [Device.deterministic,clip_length]
  have eq_:restrict (rightLayout u.port u.V.k) (Layout.refl 2) S=run u.V.machine (u.V.initial (Fields.word w)) t:=by
    rw [steps,Placement.run_exact,u.received C w r]
  exact ⟨(stopped_exact _ _ u.V.machine S).mpr (by rw [eq_];exact stop),congrArg (fun c=>c.register u.V.accept) eq_⟩
theorem reach (u:Pipeline) (x:Word) (tp space:ℕ) (ret:FileCall.Returns u.P u.port (Fields.word x) (Fields.word (lead x)) tp space)
    (value:Word→Bool) (B e:ℕ) (verifies:∀w:Word,∃t≤B*(w.length+1)^e,let C:=run u.V.machine (u.V.initial (Fields.word w)) t
      u.V.stopped C ∧ C.register u.V.accept=value w):
    ∃start≤tp+1,∀b:ℕ→Bool,∃t≤tp+1+(2*block x+2+1)+B*(block x+x.length+2)^e,
      let C:=u.combined.observed (Fields.word x) (clip b 0 t)
      u.combined.halt C ∧ C.register u.combined.D.accept=value (medium x (clip b start (block x))):=by
  let C:=run u.E.machine (u.E.initial (Fields.word x)) tp
  obtain ⟨st,ready⟩:=u.prepared _ _ tp space ret
  obtain ⟨j,hj,switch⟩:=Device.deterministicShift u.E.machine u.inner u.innerStart (fun _=>false) (u.E.initial (Fields.word x)) tp st
  let s:=j+1;refine ⟨s,Nat.succ_le_succ hj,?_⟩;intro b
  let w:=medium x (clip b s (block x))
  let H:=u.changed Guess.last C w
  obtain ⟨k,hk,g⟩:=u.guessed C x ready b s
  obtain ⟨t,ht,stop,val⟩:=verifies w
  let i:=s+(k+1)
  let Z:=u.judge.stream (Sequential.transfer u.V.control H) b i t
  obtain ⟨stopped,readout⟩:=u.adjudicated H w (u.changed_ready C (lead x) w Guess.last ready) b i t stop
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
  have hlen:w.length+1=block x+x.length+2:=by simp only [w,medium,List.length_append,List.length_cons,clip_length];omega
  rw [hlen] at ht
  refine ⟨i+t,by dsimp [i,s];omega,?_⟩;rw [timed]
  have halt_:(u.full.table false).table[code (read final)]=none:=(Device.stop_right ..).mpr ((Device.stop_right ..).mpr stopped)
  have eq_:final.register u.accept=Z.register u.V.accept:=(Sequential.registers_right ..).trans (Sequential.registers_right ..)
  exact ⟨halt_,eq_.trans (readout.trans val)⟩
end Paper7.WilliamsHierarchy.Pipeline
#print axioms Paper7.WilliamsHierarchy.Pipeline.reach
