import Paper7.CircuitOracleCounterInput

/-! Composition of ordinary fixed programs with a data-dependent running
time. The last fragment submits the actual tape contents and halts with
the returned bit in a designated control register. -/
namespace Paper7.CircuitLanguages.Relativized.Counter
open WordSimulation.MultiTape

structure Piece (r : ℕ) where
  phases : ℕ
  code : Code r phases

def Piece.thenDo (a b : Piece r) : Piece r := ⟨_,link a.code b.code⟩
def Piece.ofCode (a : Code r p) : Piece r := ⟨_,a⟩
def Piece.arith (c : CounterCode.Stmt Bool r) : Piece r := .ofCode (statement c)
def Piece.write (w : Word) : Piece r := .arith (literal w)

def Runs (a : Piece r) (x : ReductionLanguages.Input) (A : Word→Bool) (s t : Data r) (bound : ℕ) : Prop :=
  ∃q,Ends a.code x A s t q bound

theorem run_more {a : Piece r} {x : ReductionLanguages.Input} {A : Word→Bool} {s t : Data r} {n m : ℕ}
    (h : Runs a x A s t n) (lim : n≤m) : Runs a x A s t m := by
  obtain ⟨q,h⟩ := h
  exact ⟨q,budget h lim⟩

theorem run_join {a b : Piece r} {x : ReductionLanguages.Input} {A : Word→Bool} {s t u : Data r} {n m : ℕ}
    (f : Runs a x A s t n) (g : Runs b x A t u m) : Runs (a.thenDo b) x A s u (n+1+m) := by
  obtain ⟨i,f⟩ := f
  obtain ⟨j,g⟩ := g
  exact ⟨_,together f g⟩

theorem run_arith (x : ReductionLanguages.Input) (A : Word→Bool) (z : ℤ) {c : CounterCode.Stmt Bool r}
    {s t : CounterCode.Stmt.Store Bool r} {n : ℕ} (h : CounterCode.Stmt.Does c s n t) :
    Runs (.arith c) x A ⟨z,s.reg,s.out⟩ ⟨z,t.reg,t.out⟩ n :=
  ⟨_,arithmetic_end c x A z s t h⟩

theorem run_write (w : Word) (x : ReductionLanguages.Input) (A : Word→Bool) (s : Data r) :
    Runs (Piece.write w) x A s {s with word:=s.word++w} (w.length+1) :=
  run_arith x A s.cursor (print_literal w ⟨s.regs,s.word⟩)

def Piece.ask (a : Piece r) := machine (link a.code submit)

theorem ask_run {a : Piece r} {x : ReductionLanguages.Input} {A : Word→Bool} {s : Data r} {n : ℕ}
    (h : Runs a x A Data.empty s n) :
    ∃t≤n+3,let z := a.ask.execute A 0 (a.ask.initial x) t
      a.ask.command z=.halt ∧ a.ask.readout z=A s.word := by
  obtain ⟨pc,h⟩ := h
  obtain ⟨t,le,stopped,answer⟩ := physical_end (together h (submitted x A s))
  refine ⟨t,by omega,stopped,answer.trans ?_⟩
  cases v : A s.word <;> simp [link,submit]

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ask_run
