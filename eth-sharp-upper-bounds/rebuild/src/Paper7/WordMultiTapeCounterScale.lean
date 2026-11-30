import Paper7.WordMultiTapeCounterProducts

/-! A fixed multiple of the value of one head is added to another
by physical copying. The temporary starts and finishes at the origin. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt
open Call

def scaled (a d q : Fin k) : ℕ→Stmt Z k
  | 0=>.skip
  | n+1=>.seq (copyAdd a d q) (scaled a d q n)

theorem scaled_run (s : Store Z k) (a d q : Fin k) (n : ℕ) (ad : a≠d) (aq : a≠q) (dq : d≠q) (zero : s.reg q=0) :
    Does (scaled a d q n) s (n*(7*s.reg a+2)+1) (s.set d (s.reg d+n*s.reg a)) := by
  induction n generalizing s with
  | zero=>simpa [scaled,set_self] using Does.skip s
  | succ n ih=>
    let t:=s.set d (s.reg d+s.reg a)
    have value : t.reg a=s.reg a:=by simp [t,Store.set,update,ad]
    have origin : t.reg q=0:=by simp [t,Store.set,update,Ne.symm dq,zero]
    have amount : t.reg d=s.reg d+s.reg a:=set_reg .. 
    have a1:=copied s a d q ad aq dq zero
    have a2:=ih t origin
    rw [value,amount,show t.set d (s.reg d+s.reg a+n*s.reg a)=s.set d (s.reg d+(n+1)*s.reg a) from by
      dsimp [t];rw [set_twice,Nat.succ_mul];congr 1;omega] at a2
    have clock : 7*s.reg a+2+(n*(7*s.reg a+2)+1)=(n+1)*(7*s.reg a+2)+1:=by rw [Nat.succ_mul n (7*s.reg a+2)];omega
    simpa only [scaled,clock] using Does.seq a1 a2

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.scaled_run
