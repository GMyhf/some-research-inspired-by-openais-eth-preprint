import Paper7.CircuitOracleCounterLink
import Paper7.CircuitOracleCounterAssembly

/-! Finite-control fragments share a physical input cursor, all counter
heads and the complete query. A budget includes the transfer between
successive fragments. -/
namespace Paper7.CircuitLanguages.Relativized.Counter
open WordSimulation.MultiTape

structure Data (r : ℕ) where
  cursor : ℤ
  regs : Fin r→ℕ
  word : Word

def Data.atPC (d : Data r) (q : Fin p) : State r p := ⟨q,d.cursor,d.regs,d.word.reverse⟩

def Data.empty : Data r := ⟨0,fun _ => 0,[]⟩

def Ends (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (s t : Data r) (dest : Fin p) (limit : ℕ) : Prop :=
  ∃n≤limit,steps c x A (s.atPC c.first) n=t.atPC dest ∧ c.fetch dest (snapshot x (t.atPC dest))=.stop

theorem budget {c : Code r p} {x : ReductionLanguages.Input} {A : Word→Bool} {s t : Data r} {i : Fin p} {a b : ℕ}
    (h : Ends c x A s t i a) (le : a≤b) : Ends c x A s t i b := by
  obtain ⟨n,v,rest⟩ := h
  exact ⟨n,v.trans le,rest⟩

theorem together {a : Code r p} {b : Code r q} {x : ReductionLanguages.Input} {A : Word→Bool}
    {u v w : Data r} {i : Fin p} {j : Fin q} {L K : ℕ}
    (first : Ends a x A u v i L) (second : Ends b x A v w j K) :
    Ends (link a b) x A u w (Fin.natAdd p j) (L+1+K) := by
  obtain ⟨n,nb,path,halt⟩ := first
  obtain ⟨m,mb,path2,halt2⟩ := second
  obtain ⟨s,sb,switched⟩ := crossover a b x A (u.atPC a.first) n (by simpa only [path] using halt)
  rw [path] at switched
  refine ⟨s+m,by omega,?_,?_⟩
  · rw [add_steps]
    change steps _ x A (steps _ x A (relabel (Fin.castAdd q) (u.atPC a.first)) s) m=_
    rw [switched,right_steps]
    change relabel (Fin.natAdd p) (steps b x A (v.atPC b.first) m)=_
    rw [path2]
    rfl
  · rw [right_fetch]
    change route _ (b.fetch j (snapshot x (w.atPC j)))=_
    rw [halt2]
    rfl

theorem physical_end {c : Code r p} {x : ReductionLanguages.Input} {A : Word→Bool} {t : Data r} {i : Fin p} {L : ℕ}
    (h : Ends c x A Data.empty t i L) :
    ∃n≤L+1,let f := (machine c).execute A 0 ((machine c).initial x) n
      (machine c).command f=.halt ∧ (machine c).readout f=decide (i=c.accepting) := by
  obtain ⟨n,nb,path,halt⟩ := h
  have eq : steps c x A (zeroState c) n=t.atPC i := path
  have success := readout c x A n (by simpa only [eq] using halt)
  refine ⟨n+1,by omega,?_⟩
  simpa only [eq,Data.atPC] using success

theorem arithmetic_end (c : CounterCode.Stmt Bool r) (x : ReductionLanguages.Input) (A : Word→Bool)
    (z : ℤ) (s t : CounterCode.Stmt.Store Bool r) (h : CounterCode.Stmt.Does c s n t) :
    Ends (statement c) x A ⟨z,s.reg,s.out⟩ ⟨z,t.reg,t.out⟩ (c.label c.size) n := by
  obtain ⟨path,halt⟩ := statement_steps c x A z s t h
  exact ⟨n,le_rfl,path,halt⟩

def literal : Word→CounterCode.Stmt Bool r
  | [] => .skip
  | b::bs => .seq (.emit b) (literal bs)

theorem print_literal (w : Word) (s : CounterCode.Stmt.Store Bool r) :
    CounterCode.Stmt.Does (literal w) s (w.length+1) {s with out:=s.out++w} := by
  induction w generalizing s with
  | nil => simpa [literal] using CounterCode.Stmt.Does.skip s
  | cons b bs ih =>
    have h := CounterCode.Stmt.Does.seq (CounterCode.Stmt.Does.emit s b) (ih {s with out:=s.out++[b]})
    simpa [literal,List.append_assoc,Nat.add_comm] using h

def submit : Code r 3 := ⟨0,2,fun pc _ => if pc=0 then .ask 1 2 else .stop⟩

theorem submitted (x : ReductionLanguages.Input) (A : Word→Bool) (s : Data r) :
    Ends submit x A s s (if A s.word then 2 else 1) 1 := by
  refine ⟨1,le_rfl,?_,?_⟩
  · cases ans : A s.word <;> simp [steps,tick,submit,Data.atPC,ans]
  · cases A s.word <;> rfl

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.physical_end
#print axioms Paper7.CircuitLanguages.Relativized.Counter.submitted
