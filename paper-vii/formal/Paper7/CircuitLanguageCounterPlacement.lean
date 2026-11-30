import Paper7.CircuitLanguageCounterChoice
import Paper7.WordMultiTapeEmbedding

/-! Embed a parser or arithmetic/input-scanning fragment into a
larger bank of physical counter tapes. The original input and output
cursors are shared and every exterior counter remains unchanged. -/
namespace Paper7.CircuitLanguages.Preparation.CounterLayout
open Relativized Counter
abbrev Layout:=WordSimulation.MultiTape.Placement.Layout

def extend (E : Layout r R) (fallback : Fin R→α) (a : Fin r→α) (j : Fin R) :=
  (E.lookup j).elim (fallback j) a
@[simp] theorem atSlot (E : Layout r R) (a : Fin R→α) (b : Fin r→α) (i : Fin r) :
    extend E a b (E.slot i)=b i := by simp [extend,E.lookup_slot]

def project (E : Layout r R) (s : Snap R) : Snap r:=⟨s.value,s.present,s.zero ∘ E.slot⟩
def evt (E : Layout r R) : Event r p→Event R p
  | .stop=>.stop | .ask a b=>.ask a b
  | .move e=>.move ⟨e.dest,e.input,extend E (fun _=>.stay) e.counter,e.emit⟩
def program (E : Layout r R) (c : Code r p) : Code R p:=
  ⟨c.first,c.accepting,fun pc s=>evt E (c.fetch pc (project E s))⟩
def lift (E : Layout r R) (a : Piece r) : Piece R:=.ofCode (program E a.code)
def state (E : Layout r R) (base : Fin R→ℕ) (s : State r p) : State R p:=
  ⟨s.pc,s.input,extend E base s.counter,s.reversed⟩
def data (E : Layout r R) (base : Fin R→ℕ) (s : Data r) : Data R:=
  ⟨s.cursor,extend E base s.regs,s.word⟩

theorem view (E : Layout r R) (base : Fin R→ℕ) (x : ReductionLanguages.Input) (s : State r p) :
    project E (snapshot x (state E base s))=snapshot x s := by
  simp [project,snapshot,state,Function.comp_def]

theorem step (E : Layout r R) (base : Fin R→ℕ) (c : Code r p) (x : ReductionLanguages.Input)
    (A : Word→Bool) (s : State r p) : tick (program E c) x A (state E base s)=state E base (tick c x A s) := by
  simp only [tick,program,view,show (state E base s).pc=s.pc from rfl]
  cases e:c.fetch s.pc (snapshot x s) with
  | stop=>rfl
  | ask a b=>rfl
  | move m=>
    simp only [evt,edit,state,State.mk.injEq,true_and,and_true]
    funext j
    cases q:E.lookup j <;>simp [extend,q,Move.nat]

theorem all_ (E : Layout r R) (base : Fin R→ℕ) (c : Code r p) (x : ReductionLanguages.Input)
    (A : Word→Bool) (s : State r p) (t : ℕ) :
    steps (program E c) x A (state E base s) t=state E base (steps c x A s t) := by
  induction t with
  | zero=>rfl
  | succ n ih=>rw [steps,steps,ih,step]

theorem run {s t : Data r} {a : Piece r} {x : ReductionLanguages.Input} {A : Word→Bool} {n : ℕ}
    (original : Runs a x A s t n) (E : Layout r R) (base : Fin R→ℕ) :
    Runs (lift E a) x A (data E base s) (data E base t) n := by
  obtain ⟨pc,u,le,goes,stop⟩:=original
  refine ⟨pc,u,le,?_,?_⟩
  · change steps (program E a.code) x A (state E base (s.atPC a.code.first)) u=state E base (t.atPC pc)
    rw [all_,goes]
  · change evt E (a.code.fetch pc (project E (snapshot x (state E base (t.atPC pc)))))=.stop
    rw [view,stop];rfl
end Paper7.CircuitLanguages.Preparation.CounterLayout
#print axioms Paper7.CircuitLanguages.Preparation.CounterLayout.run
