import Paper7.WordMultiTapeAffineOperands

/-! Physical multiply-and-add for a rectangular word region. The
destination head advances by count times (width+1), with all unit head
moves, restoring copies, and loop tests included in the exact clock. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt
open Call

def productBody (a d j q : Fin k) : Stmt Z k:=.seq (copyAdd a d q) (.seq (.inc d) (.dec j))
def productAdd (n a d j q : Fin k) : Stmt Z k:=.seq (copyAdd n j q) (.loop j (productBody a d j q))
def productTime (n a : ℕ):=7*n+2+((7*a+5)*n+1)

theorem multiplied (s : Store Z k) (n a d j q : Fin k) (nj : n≠j) (nq : n≠q) (jq : j≠q)
    (ad : a≠d) (aj : a≠j) (aq : a≠q) (dq : d≠q) (dj : d≠j) (zj : s.reg j=0) (zq : s.reg q=0) :
    Does (productAdd n a d j q) s (productTime (s.reg n) (s.reg a)) (s.set d (s.reg d+s.reg n*(s.reg a+1))) := by
  let N:=s.reg n
  let A:=s.reg a
  let path:=fun i=>(s.set j i).set d (s.reg d+(N-i)*(A+1))
  have counter (i : ℕ) : (path i).reg j=i:=by simp [path,Store.set,update,Ne.symm dj]
  have width (i : ℕ) : (path i).reg a=A:=by simp [path,A,Store.set,update,aj,ad]
  have blank (i : ℕ) : (path i).reg q=0:=by simp [path,Store.set,update,Ne.symm dq,Ne.symm jq,zq]
  have body (i : ℕ) (hi : i<N) : Does (productBody a d j q) (path (i+1)) (7*A+4) (path i):=by
    let P:=path (i+1)
    let B:=P.set d (P.reg d+A)
    let C:=B.set d (B.reg d+1)
    have f : Does (copyAdd a d q) P (7*A+2) B:=by simpa only [B,P,width] using copied (path (i+1)) a d q ad aq dq (blank _)
    have g : Does (.inc d) B 1 C:=Does.inc .. 
    have z : Does (.dec j) C 1 (C.set j (C.reg j-1)):=Does.dec ..
    have mult : (N-i)*(A+1)=(N-(i+1))*(A+1)+(A+1):=by
      rw [show N-i=(N-(i+1))+1 from by omega,Nat.succ_mul]
    have end_ : C.set j (C.reg j-1)=path i:=by
      ext v
      · by_cases h : v=d <;> by_cases e : v=j <;> simp_all [C,B,P,path,Store.set,update]; omega
      · rfl
    have tm : 7*A+2+(1+1)=7*A+4:=by omega
    simpa only [productBody,tm,end_] using Does.seq f (Does.seq g z)
  have init : path N=s.set j N:=by
    ext v
    · by_cases e:v=d <;> simp_all [path,Store.set,update]
    · rfl
  have done_ : path 0=s.set d (s.reg d+N*(A+1)):=by
    ext v
    · by_cases e:v=d <;> by_cases jv:v=j <;> simp_all [path,Store.set,update]
    · rfl
  have first:=copied s n j q nj nq jq zq
  rw [zj,Nat.zero_add] at first
  have loop:=countdown j (productBody a d j q) path N (7*A+4) (fun i _=>counter i) body
  rw [init,done_] at loop
  have price : 1+(7*A+4)=7*A+5:=by omega
  rw [price] at loop
  exact Does.seq first loop

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.multiplied
