import Paper7.OraclePostprocessRun
import Paper7.CircuitLanguagePreparedTape

/-! Rewind a genuine complete oracle-produced file without a supplied
length counter. The actual occupancy track and its left blank are the
only sentinels. All media are preserved during the ordinary suffix. -/
namespace Paper7.CircuitLanguages.Relativized.OutputHome
open WordSimulation WordSimulation.MultiTape Sequential Preparation

def machine (M : Relativized.Machine q k) (out : Fin k):=
  Postprocess.machine M (RewindWindow.machine out blankBit) (RewindWindow.glyph .skip) 0

theorem rewound (M : Relativized.Machine q k) (out : Fin k) (A : Word→Bool)
    (x : ReductionLanguages.Input) (n : ℕ) (ys : List Bool)
    (halt : M.command (M.execute A 0 (M.initial x) n)=.halt)
    (head : (M.execute A 0 (M.initial x) n).head out=ys.length)
    (cells : ∀z b,(M.execute A 0 (M.initial x) n).tape out z b=RawWriter.sourceCell (Fields.word ys) z b):
    ∃t≤n+ys.length+3,let S:=(machine M out).execute A 0 ((machine M out).initial x) t
      (machine M out).command S=.halt ∧ S.head out=0 ∧
      S.tape=(M.execute A 0 (M.initial x) n).tape:=by
  let S:=M.execute A 0 (M.initial x) n
  have body (j : ℕ) (live : j<ys.length):blankBit (S.tape out j)=false:=by
    unfold blankBit
    rw [cells]
    simp [RawWriter.sourceCell,Fields.word,live]
  have left : blankBit (S.tape out (-1))=true:=by
    unfold blankBit
    rw [cells]
    rfl
  obtain ⟨reset,stopped⟩:=RewindWindow.open_recover S out blankBit ys.length head body left
  obtain ⟨t,ht,done_,path⟩:=Postprocess.completed M (RewindWindow.machine out blankBit)
    (RewindWindow.glyph .skip) 0 A x n (ys.length+2) halt stopped
  refine ⟨t,by omega,done_,?_,?_⟩
  · dsimp only [machine];rw [path]
    change (MultiTape.run (RewindWindow.machine out blankBit) (RewindWindow.openEntry S) (ys.length+2)).head out=0
    rw [reset];simp [RewindWindow.frame]
  · dsimp only [machine];rw [path]
    change (MultiTape.run (RewindWindow.machine out blankBit) (RewindWindow.openEntry S) (ys.length+2)).tape=S.tape
    rw [reset];rfl

def PrintsWithin (M : Relativized.Machine q k) (out : Fin k) (A : Word→Bool)
    (f : ReductionLanguages.Input→ReductionLanguages.Input) (P : ℕ→ℕ):Prop:=
  ∀x,∃t≤P x.1,let S:=M.execute A 0 (M.initial x) t
    M.command S=.halt ∧ S.head out=0 ∧ ∀z b,S.tape out z b=RawWriter.sourceCell (f x) z b

theorem converts (M : Relativized.Machine q k) (out : Fin k) (A : Word→Bool)
    (f : ReductionLanguages.Input→List Bool) (P Q : ℕ→ℕ)
    (emits : ∀x,∃t≤P x.1,let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head out=(f x).length ∧
      ∀z b,S.tape out z b=RawWriter.sourceCell (Fields.word (f x)) z b)
    (length_ : ∀x,(f x).length≤Q x.1):
    PrintsWithin (machine M out) out A (fun x=>Fields.word (f x)) (fun n=>P n+Q n+3):=by
  intro x
  obtain ⟨n,hn,halt,head,cells⟩:=emits x
  obtain ⟨t,ht,stop,home,tape⟩:=rewound M out A x n (f x) halt head cells
  have size:=length_ x
  refine ⟨t,by change t≤P x.1+Q x.1+3;omega,stop,home,?_⟩
  intro z b;rw [tape];exact cells z b

#print axioms rewound
#print axioms converts
end Paper7.CircuitLanguages.Relativized.OutputHome
