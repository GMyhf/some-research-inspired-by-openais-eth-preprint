import Paper7.NativeDfsScratchRecord
import Paper7.NativeDfsAnchorStamp

/-! A fixed reusable bank for an arbitrary original local evaluator.
The genuine request is decoded, the evaluator runs on its own tapes,
all of its visited cells are erased, and every head comes back to
the same physical origin. Only the two bounded external files and
the permanent origin bits remain. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open NativeDfsControl

def bytes (q y:Word):TapeId k→ℤ→Fin 2→Bool:=
  Sum.elim (fun i=>if i=0 then RawWriter.sourceCell (Fields.word q) else RawWriter.sourceCell (Fields.word y))
    (fun _ _ _=>false)
def Media (D:Decider) (S:Config q (2+(D.k+D.k)) 3) (x y:Word):Prop:=
  (∀i z h,S.tape (layout D.k i) z (Fin.castSucc h)=bytes (record x) (record y) i z h) ∧
  (∀i z,S.tape i z (Fin.last 2)=decide (z=0))

theorem final_bytes {r k:ℕ} (q y:Word) (o:Fin k→ℤ) (a:Fin r→Bool) (i:TapeId k) (z:ℤ) (h:Fin 2):
    let state:=placed (layout k) (framed (externalAt q y q.length 0) (blank o) (fun _ _ _=>false) stop a)
    state.tape (layout k i) z h=bytes q y i z h:=by
  change (joined (externalAt q y q.length 0) (blank o) (fun _ _ _=>false)).tape ((layout k).symm (layout k i)) z h=_
  rw [Equiv.symm_apply_apply]
  rcases i with i|i
  · fin_cases i
    · rfl
    · exact output_cells y z h
  · rcases i with i|i <;>rfl

def physical (D:Decider)(o:Fin D.k):=
  Anchor.sealed (device D o).machine (device D o).control
def initial_ (D:Decider)(o:Fin D.k)(x:Word):=
  Anchor.start ((device D o).initial (Fields.word (record x)))

theorem isolated (D:Decider) (o:Fin D.k) (x y:Word) (t W:ℕ)
    (correct:let C:=run D.machine (D.initial (Fields.word x)) t
      D.stopped C ∧ C.head o=0 ∧ ∀z b,C.tape o z b=RawWriter.sourceCell (Fields.word y) z b)
    (space:Contained D.machine (D.initial (Fields.word x)) t W):
    ∃v≤26*(x.length+y.length+t+1),
      let M:=physical D o;let I:=initial_ D o x;let S:=run M I v
      M.table[code (WordSimulation.MultiTape.read S)]=none ∧ S.head=(fun _=>0) ∧ Media D S x y ∧
      Contained M I v (16*(x.length+y.length+W+1)):=by
  let m:=device D o;let C:=m.initial (Fields.word (record x));let U:=min W t
  let H:=2*x.length+U+2;let R:=16*(x.length+y.length+U+1)
  obtain ⟨j,price,origin,r,path,stop_,heads_,bounded⟩:=record_run D o x y t W correct space
  have real:run m.machine C j=_:=path
  have original_:m.stopped (run m.machine C j):=real.symm ▸ stop_
  obtain ⟨v,cap,done_,zero,data,used⟩:=Anchor.performed m.machine C j H R (fun _=>rfl) original_ bounded (real.symm ▸ heads_)
  have tim:U≤t:=Nat.min_le_right ..;have room:U≤W:=Nat.min_le_left ..
  refine ⟨v,by dsimp only [H] at cap;omega,done_,zero,⟨?_,?_⟩,?_⟩
  · intro i z b
    change (run (Anchor.sealed m.machine C.register) (Anchor.start C) v).tape _ z b.castSucc=_
    rw [data,Anchor.below,real];exact final_bytes (record x) (record y) origin r i z b
  · intro i z
    change (run (Anchor.sealed m.machine C.register) (Anchor.start C) v).tape i z (Fin.last 2)=_
    rw [data,Anchor.upper,Bool.true_and]
  · intro u hu i
    apply larger (used u hu)
    dsimp only [H,R];omega

end Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.isolated
