import Paper7.CircuitLanguageTapeHandoff
import Paper7.CircuitLanguageBudgets

/-! A physical many-one call from the original binary input. An actual
transducer must reach its stated output word with its head at the
origin. The joined ordinary machine then runs the chosen fixed decider
on that tape, with one charged switching step and blank work tapes. -/
namespace Paper7.CircuitLanguages.Preparation
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

def PrintsWithin (D : Decider) (out : Fin D.k) (f : Input→Input) (P : ℕ→ℕ) : Prop :=
  ∀x,∃n≤P x.1,let C := run D.machine (D.initial x) n
    D.stopped C ∧ C.head out=0 ∧ ∀z b,C.tape out z b=RawWriter.sourceCell (f x) z b

theorem compiled_print (a : Piece r) (f : Input→Input) (P Q : ℕ→ℕ)
    (raw : ∀x,∃s : Data r,Runs a x (fun _ => false) Data.empty s (P x.1) ∧ s.word=Fields.bits (f x))
    (size : ∀x,(f x).1≤Q x.1) :
    PrintsWithin (warm a) (port r) f (fun n => P n+Q n+4) := by
  intro x
  obtain ⟨s,path,w⟩ := raw x
  obtain ⟨t,le,stop,head,cells⟩ := warmed path
  have length : s.word.length≤Q x.1 := by simpa [w,Fields.bits] using size x
  refine ⟨t,by change t≤P x.1+Q x.1+4;omega,stop,head,?_⟩
  simpa only [w,Fields.word_bits] using cells

theorem preimage {D V : Decider} {out : Fin D.k} {f : Input→Input} {P W L : ℕ→ℕ} {K : Language}
    (printer : PrintsWithin D out f P) (solver : ReductionLanguages.DecidesWithin V K W)
    (worst : ∀x,W (f x).1≤L x.1) :
    ReductionLanguages.DecidesWithin (call D out V) (fun x => K (f x)) (fun n => P n+1+L n) := by
  intro x
  obtain ⟨s,st,prepared,head,cells⟩ := printer x
  obtain ⟨u,ut,finished,correct⟩ := solver (f x)
  have inWord : Fields.word (Fields.bits (f x))=f x := Fields.word_bits _
  obtain ⟨t,limit,stopped,answer⟩ := called D out V x (Fields.bits (f x)) s u prepared head
    (by simpa only [inWord] using cells) (by simpa only [inWord] using finished)
  rw [inWord] at answer
  refine ⟨t,by change t≤P x.1+1+L x.1;have h:=worst x;omega,stopped,?_⟩
  exact answer ▸ correct

theorem local_preimage {D V : Decider} {out : Fin D.k} {f : Input→Input} {P W : ℕ→ℕ} {K : Language}
    (printer : PrintsWithin D out f P) (solver : ReductionLanguages.DecidesWithin V K W) (x : Input) :
    let M := call D out V
    ∃t≤P x.1+1+W (f x).1,let C := run M.machine (M.initial x) t
      M.stopped C ∧ (C.register M.accept=true ↔ K (f x)) := by
  obtain ⟨s,st,prepared,head,cells⟩ := printer x
  obtain ⟨u,ut,finished,correct⟩ := solver (f x)
  have inWord := Fields.word_bits (f x)
  obtain ⟨t,limit,stopped,answer⟩ := called D out V x (Fields.bits (f x)) s u prepared head
    (by simpa only [inWord] using cells) (by simpa only [inWord] using finished)
  rw [inWord] at answer
  exact ⟨t,by omega,stopped,answer ▸ correct⟩

end Paper7.CircuitLanguages.Preparation
#print axioms Paper7.CircuitLanguages.Preparation.compiled_print
#print axioms Paper7.CircuitLanguages.Preparation.preimage
