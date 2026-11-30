import Paper7.NativeDfsExternalClean

/-! An ordinary two-track table exposes the complete request and reply
and nothing else on the reusable tapes. Every intermediate head and
both real file tracks are measured at the fixed physical origin. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open NativeDfsControl

theorem linked (D:Decider) (o:Fin D.k) (input:Input) (t:ℕ):
    run (binary D o).machine ((binary D o).initial input) t=
      TrackPairs.media (b:=2) (Anchor.jacket false (run (clean D o) (begin_ D o input) t)):=by
  rw [binary_entry];change run (TrackPairs.machine (b:=2) (Anchor.carried _)) _ _=_
  rw [TrackPairs.run_exact,Anchor.follows]

theorem ordinary (D:Decider) (o:Fin D.k) (x y:Word) (t W:ℕ)
    (correct:let C:=run D.machine (D.initial (Fields.word x)) t
      D.stopped C ∧ C.head o=0 ∧ ∀z b,C.tape o z b=RawWriter.sourceCell (Fields.word y) z b)
    (space:Contained D.machine (D.initial (Fields.word x)) t W):
    ∃v≤28*(x.length+y.length+t+1),
      let M:=binary D o;let I:=M.initial (Fields.word (record x));let S:=run M.machine I v
      M.stopped S ∧ S.head=(fun _=>0) ∧
      (∀i z b lane,S.tape (TrackPairs.index (layout D.k i) lane) z b=
        if lane=(0:Fin 2) then bytes (record x) (record y) i z b else false) ∧
      (∀z b,S.tape (outputTape D o) z b=RawWriter.sourceCell (Fields.word (record y)) z b) ∧
      Contained M.machine I v (16*(x.length+y.length+W+1)):=by
  let M:=clean D o;let source:=Fields.word (record x);let I:=begin_ D o source
  obtain ⟨v,price,halt,heads_,low,clear_,within⟩:=cleaned D o x y t W correct space
  let C:=run M I v;let S:=run (binary D o).machine ((binary D o).initial source) v
  have path:S=TrackPairs.media (b:=2) (Anchor.jacket false C):=linked D o source v
  have all_ (i:TapeId D.k) (z:ℤ) (b:Fin 2) (lane:Fin 2):
      S.tape (TrackPairs.index (layout D.k i) lane) z b=if lane=0 then bytes (record x) (record y) i z b else false:=by
    rw [path]
    change (Anchor.jacket false C).tape (TrackPairs.coordinates (TrackPairs.index (layout D.k i) lane)).1 z
      (TrackPairs.index (TrackPairs.coordinates (TrackPairs.index (layout D.k i) lane)).2 b)=_
    simp only [TrackPairs.coordinates_index]
    fin_cases lane
    · change (Anchor.jacket false C).tape _ z (TrackPairs.index (0:Fin 2) b)=bytes _ _ i z b
      rw [show TrackPairs.index (0:Fin 2) b=b.castSucc.castSucc by fin_cases b <;>rfl,Anchor.below];exact low i z b
    · change (Anchor.jacket false C).tape _ z (TrackPairs.index (1:Fin 2) b)=false
      fin_cases b
      · change (Anchor.jacket false C).tape _ z (Fin.last 2).castSucc=false
        rw [Anchor.below];exact clear_ _ _
      · change (Anchor.jacket false C).tape _ z (Fin.last 3)=false
        rw [Anchor.upper];rfl
  refine ⟨v,price,?_,?_,all_,?_,?_⟩
  · change (binary D o).stopped S
    rw [path];apply (TrackPairs.stopped ..).mpr;apply (Anchor.done_ ..).mpr;exact halt
  · change S.head=_;rw [path];funext i
    change C.head (TrackPairs.coordinates i).1=0
    exact congrFun heads_ _
  · intro z b;exact all_ dst z b 0
  · intro j hj i
    rw [linked]
    exact within j hj (TrackPairs.coordinates i).1

end Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.ordinary
