import Paper7.WordMultiTapeCounterAssembly

/-! Reusable loops with exact counter-head costs. A single countdown pays
one final zero test; each live iteration pays a test and its entire body. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt

@[ext] theorem Store.extensional {s t : Store Z k} (r : ∀i,s.reg i=t.reg i) (out : s.out=t.out) : s=t := by
  cases s;cases t;congr 1;exact funext r

def Store.set (s : Store Z k) (i : Fin k) (x : ℕ) := {s with reg:=update s.reg i x}

theorem set_self (s : Store Z k) (i : Fin k) : s.set i (s.reg i)=s := by
  ext j
  · by_cases e : j=i <;> simp [Store.set,update,e]
  · rfl

theorem countdown (i : Fin k) (body : Stmt Z k) (path : ℕ→Store Z k) (n c : ℕ)
    (counter : ∀j,j≤n→(path j).reg i=j)
    (descend : ∀j,j<n→Does body (path (j+1)) c (path j)) :
    Does (.loop i body) (path n) ((1+c)*n+1) (path 0) := by
  induction n with
  | zero=>simpa using (Does.stop (a := body) (counter 0 le_rfl))
  | succ n ih=>
    have nz : (path (n+1)).reg i≠0:=by rw [counter _ le_rfl];omega
    have recurse:=ih (fun j h=>counter j (by omega)) (fun j h=>descend j (by omega))
    have actual:=Does.again nz (descend n (by omega)) recurse
    simpa only [Nat.mul_succ] using (by convert actual using 1;omega : Does (.loop i body) (path (n+1)) ((1+c)*n+(1+c)+1) (path 0))

def clear (i : Fin k) : Stmt Z k := .loop i (.dec i)
def move (i j : Fin k) : Stmt Z k := .loop i (.seq (.dec i) (.inc j))
def emitUnary (i : Fin k) (x : Z) : Stmt Z k := .loop i (.seq (.emit x) (.dec i))

theorem cleared (s : Store Z k) (i : Fin k) : Does (clear i) s (2*s.reg i+1) (s.set i 0) := by
  let path:=fun j=>s.set i j
  have reg : ∀j,(path j).reg i=j:=by intro j;simp [path,Store.set,update]
  have step (j : ℕ) : Does (.dec i) (path (j+1)) 1 (path j) := by
    convert Does.dec (path (j+1)) i using 1
    ext z
    · by_cases e : z=i <;> simp [path,Store.set,update,e]
    · rfl
  have total:=countdown i (.dec i) path (s.reg i) 1 (fun j _=>reg j) (fun j _=>step j)
  simpa [clear,path,set_self] using total

theorem moved (s : Store Z k) (i d : Fin k) (ne : i≠d) :
    Does (move i d) s (3*s.reg i+1) ((s.set i 0).set d (s.reg d+s.reg i)) := by
  let path:=fun j=>(s.set i j).set d (s.reg d+(s.reg i-j))
  have reg : ∀j,(path j).reg i=j:=by intro j;simp [path,Store.set,update,ne]
  have step (j : ℕ) (live : j<s.reg i) : Does (.seq (.dec i) (.inc d)) (path (j+1)) 2 (path j) := by
    let middle:=(path (j+1)).set i j
    have A : Does (.dec i) (path (j+1)) 1 middle:=by simpa [middle,Store.set,reg] using Does.dec (path (j+1)) i
    have B : Does (.inc d) middle 1 (path j):=by
      convert Does.inc middle d using 1
      ext z
      · by_cases h : z=d <;> by_cases e : z=i <;> simp_all [middle,path,Store.set,update]
        omega
      · rfl
    exact Does.seq A B
  have first : path (s.reg i)=s:=by simp [path,set_self]
  have all_:=countdown i _ path (s.reg i) 2 (fun j _=>reg j) step
  simpa [move,first,path] using all_

theorem emitted (s : Store Z k) (i : Fin k) (x : Z) :
    Does (emitUnary i x) s (3*s.reg i+1) {s.set i 0 with out:=s.out++List.replicate (s.reg i) x} := by
  let path:=fun j=>{s.set i j with out:=s.out++List.replicate (s.reg i-j) x}
  have reg : ∀j,(path j).reg i=j:=by intro j;simp [path,Store.set,update]
  have step (j : ℕ) (live : j<s.reg i) : Does (.seq (.emit x) (.dec i)) (path (j+1)) 2 (path j) := by
    let middle:Store Z k:={path (j+1) with out:=(path (j+1)).out++[x]}
    have A : Does (.emit x) (path (j+1)) 1 middle:=Does.emit _ _
    have B : Does (.dec i) middle 1 (path j):=by
      convert Does.dec middle i using 1
      ext z
      · by_cases e : z=i <;> simp [middle,path,Store.set,update,e]
      · have h : s.reg i-j=(s.reg i-(j+1))+1:=by omega
        simp only [middle,path,h,List.replicate_succ',List.append_assoc]
    exact Does.seq A B
  have first : path (s.reg i)=s:=by simp [path,set_self]
  have actual:=countdown i _ path (s.reg i) 2 (fun j _=>reg j) step
  simpa [emitUnary,first,path] using actual

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.countdown
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.moved
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.emitted
