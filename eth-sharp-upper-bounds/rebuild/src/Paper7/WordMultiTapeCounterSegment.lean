import Paper7.WordMultiTapeCounterFold

/-! Any terminating execution of the current input symbol's program
is realized without stuttering. The next true step advances the input
head and preserves the registers and the physical append stream. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold

theorem held (T : Program Q Z k) (s : State Q Z k) (h : T s.pc=.halt) (n : ℕ) : eval T s n=s:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [eval,ih,tick,h]

theorem start_tick (T : Program Q Z k) (s : State Q Z k) (n : ℕ) : eval T s (n+1)=eval T (tick T s) n:=by
  rw [Nat.add_comm n 1,eval_add]
  rfl

theorem segment (A : Compiler Q X Z q b) (P : X→Program Q Z k)
    (f : ℤ→Option X) (p : ℤ) (x : X) (h : f p=some x) (s : State Q Z k) (n : ℕ)
    (halt : P x (eval (P x) s n).pc=.halt) :
    ∃u,u≤n+1 ∧ run (machine A P) (frame A P f p s) u=
      frame A P f (p+1) {(eval (P x) s n) with pc:=A.entry} := by
  induction n generalizing s with
  | zero=>
    change P x s.pc=.halt at halt
    exact ⟨1,le_rfl,end_step A P f p s x h (by rw [halt];rfl)⟩
  | succ n ih=>
    by_cases done_ : P x s.pc=.halt
    · rw [held _ _ done_ (n+1)]
      exact ⟨1,by omega,end_step A P f p s x h (by rw [done_];rfl)⟩
    · have active : stopped (P x s.pc)=false:=by cases eq : P x s.pc <;> simp_all [stopped]
      rw [start_tick] at halt ⊢
      obtain ⟨u,hu,ran⟩:=ih (tick (P x) s) halt
      have first:=live_step A P f p s x h active
      refine ⟨1+u,by omega,?_⟩
      rw [RecordSource.Printer.run_add]
      change run (machine A P) (step (machine A P) (frame A P f p s)) u=_
      rw [first,ran]

def index (r j : ℕ) : Fin (2^r):=Fin.ofNat _ j

def assembled (r : ℕ) (f : X→Stmt Z k) (x : X) : Program (Fin (2^r)) Z k:=
  fun p=>if p.val<(f x).size then Stmt.fetch (index r) (f x) 0 (f x).size p.val else .halt

theorem position (r i : ℕ) (fit : i<2^r) : (index r i).val=i:=Nat.mod_eq_of_lt fit

theorem installed (r : ℕ) (f : X→Stmt Z k) (x : X) (fits : (f x).size<2^r) :
    Stmt.Installed (assembled r f x) (index r) (f x) 0 (f x).size := by
  apply Stmt.located
  intro j h
  simp only [Nat.zero_add,assembled,position r j (h.trans fits),if_pos h]

def compiler (r : ℕ) (symbol : Streaming.Alphabet (Option X) (b+1)) (output : Z→Fin (b+1)→Bool) (blank : Z) :
    Compiler (Fin (2^r)) X Z r b:=⟨Stmt.control r,symbol,output,blank,index r 0⟩

theorem statement (r : ℕ) (symbol : Streaming.Alphabet (Option X) (b+1)) (output : Z→Fin (b+1)→Bool) (blank : Z)
    (f : X→Stmt Z k) (x : X) (limit : (f x).size<2^r) (stream : ℤ→Option X) (p : ℤ) (at_ : stream p=some x)
    (s t : Stmt.Store Z k) (n : ℕ) (work : Stmt.Does (f x) s n t) :
    let A:=compiler r symbol output blank
    let P:=assembled r f
    ∃u,u≤n+1 ∧ run (machine A P) (frame A P stream p (s.atPC A.entry)) u=
      frame A P stream (p+1) (t.atPC A.entry) := by
  let A:=compiler r symbol output blank
  let P:=assembled r f
  have evaluated:=Stmt.sound work (P x) (index r) 0 (f x).size (installed r f x limit)
  have stop : P x (index r (f x).size)=.halt:=by simp [P,assembled,position r _ limit]
  obtain ⟨u,hu,ran⟩:=segment A P stream p x at_ (s.atPC (index r 0)) n (by rw [evaluated];exact stop)
  rw [evaluated] at ran
  exact ⟨u,hu,ran⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.statement
