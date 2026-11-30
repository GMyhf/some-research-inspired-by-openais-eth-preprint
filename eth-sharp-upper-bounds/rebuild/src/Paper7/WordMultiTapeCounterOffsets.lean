import Paper7.WordMultiTapeCounterCopy

/-! Adding a statically fixed offset takes one physical increment per
unit. The final empty statement costs one jump. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt

def advance (i : Fin k) : ℕ→Stmt Z k
  | 0=>.skip
  | n+1=>.seq (.inc i) (advance i n)

theorem advanced (s : Store Z k) (i : Fin k) (n : ℕ) : Does (advance i n) s (n+1) (s.set i (s.reg i+n)) := by
  induction n generalizing s with
  | zero=>simpa [advance,set_self] using Does.skip s
  | succ n ih=>
    let S:=s.set i (s.reg i+1)
    have A : Does (.inc i) s 1 S:=Does.inc .. 
    have req:=Does.seq A (ih S)
    have target : S.set i (S.reg i+n)=s.set i (s.reg i+(n+1)):=by
      ext j
      · by_cases e:j=i <;> simp [S,Store.set,update,e]
        omega
      · rfl
    simpa only [advance,target,show 1+(n+1)=n+1+1 from by omega] using req

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.advanced
