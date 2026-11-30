import Paper7.WordMultiTapeAffineOperands

/-! Subtract a runtime word stride while preserving its width register.
This moves a backward geometry cursor from one original name to the
previous one at unit tape speed. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt
open Call

def subtractWord (a d j q : Fin k) : Stmt Z k:=
  .seq (copyAdd a j q) (.seq (.loop j (.seq (.dec d) (.dec j))) (.dec d))

theorem subtracted (s : Store Z k) (a d j q : Fin k) (aj : a≠j) (aq : a≠q) (jq : j≠q)
    (dj : d≠j) (zj : s.reg j=0) (zq : s.reg q=0) :
    Does (subtractWord a d j q) s (10*s.reg a+4) (s.set d (s.reg d-(s.reg a+1))) := by
  let n:=s.reg a
  let path:=fun i=>(s.set j i).set d (s.reg d-(n-i))
  have count (i : ℕ) : (path i).reg j=i:=by simp [path,Store.set,update,Ne.symm dj]
  have body (i : ℕ) (hi : i<n) : Does (.seq (.dec d) (.dec j)) (path (i+1)) 2 (path i):=by
    let P:=path (i+1)
    let A:=P.set d (P.reg d-1)
    have l : Does (.dec d) P 1 A:=Does.dec ..
    have r : Does (.dec j) A 1 (A.set j (A.reg j-1)):=Does.dec ..
    have eq : A.set j (A.reg j-1)=path i:=by
      ext v
      · by_cases ed:v=d <;> by_cases ej:v=j <;> simp_all [A,P,path,Store.set,update]; omega
      · rfl
    exact eq ▸ Does.seq l r
  have init : path n=s.set j n:=by
    ext v
    · by_cases e:v=d <;> simp_all [path,Store.set,update]
    · rfl
  have last : path 0=s.set d (s.reg d-n):=by
    ext v
    · by_cases ed:v=d <;> by_cases ej:v=j <;> simp_all [path,Store.set,update]
    · rfl
  have A:=copied s a j q aj aq jq zq
  rw [zj,Nat.zero_add] at A
  have B:=countdown j (.seq (.dec d) (.dec j)) path n 2 (fun i _=>count i) body
  rw [init,last] at B
  have C:=Does.dec (s.set d (s.reg d-n)) d
  change Does (.dec d) _ 1 ((s.set d _).set d ((s.set d (s.reg d-n)).reg d-1)) at C
  rw [set_reg,set_twice,show s.reg d-n-1=s.reg d-(n+1) from by omega] at C
  have price : 7*s.reg a+2+((1+2)*n+1+1)=10*s.reg a+4:=by dsimp [n];omega
  simpa only [subtractWord,price] using Does.seq A (Does.seq B C)

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.subtracted
