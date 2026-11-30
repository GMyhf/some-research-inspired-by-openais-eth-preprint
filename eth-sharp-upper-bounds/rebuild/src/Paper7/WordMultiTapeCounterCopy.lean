import Paper7.WordMultiTapeCounterLoops

/-! Copy and restore a dynamic unary register. There is no primitive
unbounded-register assignment. A move to two destinations and a restoring
pass account for each physical head increment and each zero test. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt

def spread (i d q : Fin k) : Stmt Z k := .loop i (.seq (.dec i) (.seq (.inc d) (.inc q)))
def copyAdd (i d q : Fin k) : Stmt Z k := .seq (spread i d q) (move q i)
def emitKept (i d q : Fin k) (x : Z) : Stmt Z k := .seq (copyAdd i d q) (emitUnary d x)

theorem distributed (s : Store Z k) (i d q : Fin k) (id_ : i≠d) (iq : i≠q) (dq : d≠q) :
    Does (spread i d q) s (4*s.reg i+1) (((s.set i 0).set d (s.reg d+s.reg i)).set q (s.reg q+s.reg i)) := by
  let path:=fun j=>((s.set i j).set d (s.reg d+(s.reg i-j))).set q (s.reg q+(s.reg i-j))
  have reg : ∀j,(path j).reg i=j:=by intro j;simp [path,Store.set,update,id_,iq]
  have step (j : ℕ) (live : j<s.reg i) :
      Does (.seq (.dec i) (.seq (.inc d) (.inc q))) (path (j+1)) 3 (path j) := by
    let S:=(path (j+1)).set i j
    let T:=S.set d (S.reg d+1)
    have A : Does (.dec i) (path (j+1)) 1 S:=by simpa [S,Store.set,reg] using Does.dec (path (j+1)) i
    have B : Does (.inc d) S 1 T:=Does.inc .. 
    have C : Does (.inc q) T 1 (path j):=by
      convert Does.inc T q using 1
      ext z
      · by_cases hq : z=q <;> by_cases hd : z=d <;> by_cases hi : z=i <;> simp_all [T,S,path,Store.set,update] <;> omega
      · rfl
    exact Does.seq A (Does.seq B C)
  have first : path (s.reg i)=s:=by simp [path,set_self]
  have actual:=countdown i _ path (s.reg i) 3 (fun j _=>reg j) step
  simpa [spread,first,path] using actual

theorem copied (s : Store Z k) (i d q : Fin k) (id_ : i≠d) (iq : i≠q) (dq : d≠q) (empty : s.reg q=0) :
    Does (copyAdd i d q) s (7*s.reg i+2) (s.set d (s.reg d+s.reg i)) := by
  let S:=((s.set i 0).set d (s.reg d+s.reg i)).set q (s.reg q+s.reg i)
  have A : Does (spread i d q) s (4*s.reg i+1) S:=distributed s i d q id_ iq dq 
  have B:=moved S q i (Ne.symm iq)
  have regs : S.reg q=s.reg i ∧ S.reg i=0:=by simp [S,Store.set,update,empty,id_,iq]
  have time : 4*s.reg i+1+(3*S.reg q+1)=7*s.reg i+2:=by rw [regs.1];omega
  have end_ : (S.set q 0).set i (S.reg i+S.reg q)=s.set d (s.reg d+s.reg i):=by
    ext z
    · by_cases hq : z=q <;> by_cases hd : z=d <;> by_cases hi : z=i <;> simp_all [S,Store.set,update]
    · rfl
  simpa only [copyAdd,time,end_] using Does.seq A B

theorem kept (s : Store Z k) (i d q : Fin k) (x : Z) (id_ : i≠d) (iq : i≠q) (dq : d≠q)
    (ed : s.reg d=0) (eq : s.reg q=0) :
    Does (emitKept i d q x) s (10*s.reg i+3) {s with out:=s.out++List.replicate (s.reg i) x} := by
  let S:=s.set d (s.reg d+s.reg i)
  have A : Does (copyAdd i d q) s (7*s.reg i+2) S:=copied s i d q id_ iq dq eq 
  have B:=emitted S d x
  have reg : S.reg d=s.reg i:=by simp [S,Store.set,update,ed]
  have time : 7*s.reg i+2+(3*S.reg d+1)=10*s.reg i+3:=by rw [reg];omega
  have end_ : ({S.set d 0 with out:=S.out++List.replicate (S.reg d) x}:Store Z k)={s with out:=s.out++List.replicate (s.reg i) x}:=by
    ext z
    · by_cases h : z=d <;> simp_all [S,Store.set,update]
    · rw [reg];rfl
  simpa only [emitKept,time,end_] using Does.seq A B

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.copied
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.kept
