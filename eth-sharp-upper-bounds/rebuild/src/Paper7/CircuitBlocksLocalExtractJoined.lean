import Paper7.CircuitBlocksLocalExtractRouting

namespace Paper7.CircuitBlocks.Boundary.EntryExtract
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical
open Placement.Shared

def File (o:Fin k) (h:Fin B) (M:Machine q k B) (C:Config q k B) (t width:ℕ) (xs:List Bool):Prop:=
  let P:=joint o h M;let I:=begin_ o h C;let R:=run P I t
  Walsh.Replay.Contained P I t width ∧ P.table.get (code (read R))=none ∧ R.head ((receiver 3 k).slot 2)=0 ∧
    ∀z b,R.tape ((receiver 3 k).slot 2) z ((receiver 2 B).slot b)=Relativized.RawWriter.sourceCell (Fields.word xs) z b

theorem joined (o:Fin k) (h:Fin B) (M:Machine q k B) (C:Config q k B) (t W:ℕ) (xs:List Bool)
    (zero:∀i,C.head i=0) (previous:Relay.Loader.Answer M C o h t W 1 (xs.length+1+xs.length) (Walsh.Exported.word xs)):
    ∃v,v≤t+1+(3*xs.length+4) ∧ File o h M C v (W+(3*xs.length+4)) xs:=by
  let u:=3*xs.length+4;let T:=srcLayout o;let G:=bitLayout h
  let L:=outside o h M;let R:=inside k B;let I:=host o h C
  let last:=run M C t;let A:=host o h last;let X:=receive o h last;let Y:=run R X u
  let data_:=sharedBit (fun z=>last.tape o z h)
  have work:run L I t=A:=Placement.run_fill ..
  obtain ⟨leftSpace,stop,head_,word_⟩:=previous
  have stopped:L.table[code (read (run L I t))]=none:=by
    rw [work];apply (Placement.stopped_exact T G M A).mpr
    rw [show Placement.restrict T G A=last from Placement.restrict_fill ..];exact stop
  have restrict:Placement.restrict (receiver 3 k) (receiver 2 B) X=boot data_:=receives o h last head_
  obtain ⟨copy_,done_,home_,bytes⟩:=extracted data_ xs word_
  have sim:Placement.restrict (receiver 3 k) (receiver 2 B) Y=final_ data_ xs:=by
    rw [show Placement.restrict (receiver 3 k) (receiver 2 B) Y=run device (Placement.restrict (receiver 3 k) (receiver 2 B) X) u from Placement.run_exact ..,restrict]
    exact copy_
  have rightStopped:R.table.get (code (read Y))=none:=by
    apply (Placement.stopped_exact (receiver 3 k) (receiver 2 B) device Y).2
    change device.table.get (code (read (Placement.restrict (receiver 3 k) (receiver 2 B) Y)))=none
    rw [sim];exact done_
  have place:Walsh.Replay.Contained L I t W:=by
    have small:Walsh.Replay.Contained M (Placement.restrict T G I) t W:=by rw [show Placement.restrict T G I=C from Placement.restrict_fill ..];exact leftSpace
    have bound_:=Walsh.Replay.placed_space T G M I t 0 W (fun i=>by rw [show I.head i=0 from zero_heads o h C zero i];simp) small
    simpa only [Nat.zero_add] using bound_
  have scan:Walsh.Replay.Contained device (boot data_) u u:=by
    intro s hs i;have old:=reach device (boot data_) s i
    have z:(boot data_).head i=0:=by fin_cases i <;> rfl
    rw [z] at old;exact ⟨by omega,by omega⟩
  have range:∀i,-(W:ℤ)≤X.head i ∧ X.head i≤(W:ℤ):=by
    intro i;have range:=place t le_rfl i;rw [work] at range;exact range
  have full:Walsh.Replay.Contained R X u (W+u):=Walsh.Replay.placed_space _ _ device X u W u range (by rw [restrict];exact scan)
  let ctl:=PairMedia.glyph 0
  obtain ⟨v,fee,space,run_⟩:=Walsh.Replay.sequential_space L R ctl ctl I t u W (W+u) place stopped (by rw [work];exact full)
  rw [work] at run_
  have state:run (joint o h M) (begin_ o h C) v=Sequential.rightState A.register Y:=run_
  have cap:max W (W+u)=W+u:=max_eq_right (Nat.le_add_right ..)
  rw [cap] at space
  refine ⟨v,fee,space,?_,?_,?_⟩
  · rw [state];exact (Sequential.right_stopped L R ctl A.register Y).2 rightStopped
  · rw [state];exact (congrArg (fun D=>D.head 2) sim).trans home_
  · intro z b;rw [state];exact (congrArg (fun D=>D.tape 2 z b) sim).trans (bytes z b)

end Paper7.CircuitBlocks.Boundary.EntryExtract
#print axioms Paper7.CircuitBlocks.Boundary.EntryExtract.joined

