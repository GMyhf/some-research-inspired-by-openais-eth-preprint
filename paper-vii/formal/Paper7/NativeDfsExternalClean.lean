import Paper7.NativeDfsAnchoredExternal
import Paper7.NativeDfsAnchorRelease
import Paper7.CircuitLanguageTrackPairs

namespace Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open NativeDfsControl

def clean (D:Decider)(o:Fin D.k):=Anchor.release (physical D o)
def begin_ (D:Decider)(o:Fin D.k)(x:Input):=
  Anchor.opening (Anchor.start ((device D o).initial x))
def ctrl (D:Decider)(o:Fin D.k):=(begin_ D o (Fields.word [])).register
def binaryProgram (D:Decider)(o:Fin D.k):=TrackPairs.machine (b:=2) (Anchor.carried (clean D o))
def binary (D:Decider) (o:Fin D.k):Decider:=⟨_,_,binaryProgram D o,ctrl D o,0⟩
def outputTape (D:Decider) (o:Fin D.k):Fin (binary D o).k:=
  TrackPairs.index (layout D.k dst) (0:Fin 2)

theorem cleaned (D:Decider) (o:Fin D.k) (x y:Word) (t W:ℕ)
    (correct:let C:=run D.machine (D.initial (Fields.word x)) t
      D.stopped C ∧ C.head o=0 ∧ ∀z b,C.tape o z b=RawWriter.sourceCell (Fields.word y) z b)
    (space:Contained D.machine (D.initial (Fields.word x)) t W):
    ∃v≤28*(x.length+y.length+t+1),
      let M:=clean D o;let I:=begin_ D o (Fields.word (record x));let S:=run M I v
      M.table[code (WordSimulation.MultiTape.read S)]=none ∧ S.head=(fun _=>0) ∧
      (∀i z h,S.tape (layout D.k i) z (Fin.castSucc h)=bytes (record x) (record y) i z h) ∧
      (∀i z,S.tape i z (Fin.last 2)=false) ∧ Contained M I v (16*(x.length+y.length+W+1)):=by
  let M:=physical D o;let I:=initial_ D o x
  obtain ⟨j,cost,stopped,home,media,inner⟩:=isolated D o x y t W correct space
  obtain ⟨v,lim,halt,heads,files,used⟩:=Anchor.left_clean M I j _ stopped inner home media.2
  refine ⟨v,by omega,halt,heads,?_,?_,used⟩
  · intro i z h
    change (run (Anchor.release M) (Anchor.opening I) v).tape _ z h.castSucc=_
    rw [files,Anchor.releasedTape,if_neg (Fin.castSucc_ne_last h)];exact media.1 i z h
  · intro i z
    change (run (Anchor.release M) (Anchor.opening I) v).tape i z (Fin.last 2)=_
    rw [files,Anchor.releasedTape,if_pos rfl]

theorem raw_low (ctrl_:Fin q→Bool) (x:Input) (i:Fin k) (z:ℤ) (b:Fin 2):
    (TrackPairs.raw (b:=2) ctrl_ x).tape i z b.castSucc.castSucc=
      if i.val=0 then RawWriter.sourceCell x z b else false:=by
  by_cases neg:z<0
  · simp [TrackPairs.raw,RawWriter.sourceCell,neg,show ¬0≤z by omega]
  · by_cases finite:z.toNat<x.1
    · by_cases first:i.val=0
      · fin_cases b <;>simp [TrackPairs.raw,RawWriter.sourceCell,neg,show 0≤z by omega,finite,first]
      · simp [TrackPairs.raw,first]
    · simp [TrackPairs.raw,RawWriter.sourceCell,neg,finite]

theorem raw_high (ctrl_:Fin q→Bool) (x:Input) (i:Fin k) (z:ℤ) (b:Fin 4) (high:2≤b.val):
    (TrackPairs.raw (b:=2) ctrl_ x).tape i z b=false:=by
  simp only [TrackPairs.raw,show b.val≠0 by omega,show b.val≠1 by omega,if_false,decide_false]
  split <;>rfl

theorem binary_entry (D:Decider) (o:Fin D.k) (x:Input):
    (binary D o).initial x=TrackPairs.media (b:=2) (Anchor.jacket false (begin_ D o x)):=by
  refine (TrackPairs.initial (b:=2) (Anchor.carried (clean D o)) (ctrl D o) 0 x).trans ?_
  apply congrArg (TrackPairs.media (b:=2))
  apply config_ext
  · rfl
  · rfl
  · funext i z h
    refine Fin.lastCases ?_ (fun b=>?_) h
    · rw [raw_high _ _ _ _ _ (by decide),Anchor.upper];rfl
    · rw [Anchor.below]
      change (TrackPairs.raw (b:=2) (ctrl D o) x).tape i z b.castSucc=(Anchor.jacket false ((device D o).initial x)).tape i z b
      refine Fin.lastCases ?_ (fun l=>?_) b
      · rw [raw_high _ _ _ _ _ (by decide),Anchor.upper];rfl
      · rw [raw_low,Anchor.below,source_cells]

end Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.binary_entry
