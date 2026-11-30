import Paper7.WordMultiTapeUnaryLoading

/-! Compile a fixed structured counter algorithm to one genuinely
halting ordinary machine that accepts finite unary parameter words at
zero heads, loads them, and leaves the emitted bytes on the output tape. -/
namespace Paper7.WordSimulation.MultiTape.UnaryLoader
open CounterCode CounterCode.Stmt

def core (c : Stmt Z k) (digits : Z→Fin (b+1)→Bool) (blank : Z) :=
  Placement.machine (identity k) (lower b) (CounterCode.machine (Compact.target c digits blank) (Compact.program c))

def boot (c : Stmt Z k) := (control (Compact.bits c)).put (Compact.label c 0)

def fromUnary (c : Stmt Z k) (digits : Z→Fin (b+1)→Bool) (blank : Z) :=
  Sequential.machine (machine k (b+1)) (core c digits blank) (boot c)

def input {b : ℕ} (c : Stmt Z k) (ns : Fin k→ℕ) := Sequential.leftState (boot c) (raw (b := b+1) ns)

theorem ordinary {c : Stmt Z k} (digits : Z→Fin (b+1)→Bool) (blank : Z) (isBlank : digits blank=fun _=>false)
    (ns : Fin k→ℕ) (N : ℕ) (max_ : ∀i,ns i≤N) {t : Store Z k} (h : Does c ⟨ns,[]⟩ n t) :
    ∃v,v≤N+n+2 ∧
      let C:=run (fromUnary c digits blank) (input c ns) v
      (∀i,C.head i.castSucc=(t.reg i:ℤ)) ∧ C.head (Fin.last k)=(t.out.length:ℤ) ∧
      (∀z j,C.tape (Fin.last k) z j.castSucc=digits (Streaming.sym blank t.out z) j) ∧
      (fromUnary c digits blank).table[code (read C)]=none := by
  let A:=Compact.target c digits blank
  let P:=Compact.program c
  let R:=Sequential.transfer (boot c) (run (machine k (b+1)) (raw ns) (1+N))
  let finish:=CounterCode.frame A P (t.atPC (Compact.label c c.size))
  have selected : Placement.restrict (identity k) (lower b) R=CounterCode.frame A P ((⟨ns,[]⟩:Store Z k).atPC (Compact.label c 0)):=by
    dsimp only [R]
    rw [loaded]
    exact substate A P _ ns N max_ isBlank
  have small:=Compact.ordinary digits blank h
  let last_:=run (core c digits blank) R n
  have sub : Placement.restrict (identity k) (lower b) last_=run (CounterCode.machine A P)
      (CounterCode.frame A P ((⟨ns,[]⟩:Store Z k).atPC (Compact.label c 0))) n:=by
    exact (Placement.run_exact (identity k) (lower b) (CounterCode.machine A P) R n).trans (congrArg (fun s=>run (CounterCode.machine A P) s n) selected)
  have exact_ : Placement.restrict (identity k) (lower b) last_=finish:=sub.trans small.1
  have stop : (core c digits blank).table[code (read last_)]=none:=by
    apply (Placement.stopped_exact (identity k) (lower b) (CounterCode.machine A P) last_).2
    simp only [sub];exact small.2
  obtain ⟨v,hv,halt,both⟩:=Sequential.stopped_composition (machine k (b+1)) (core c digits blank)
    (boot c) (boot c) (raw ns) (1+N) n (terminated ns N max_) stop
  change run (fromUnary c digits blank) (input c ns) v=Sequential.rightState _ last_ at both
  refine ⟨v,by omega,?_,?_,?_,halt⟩
  · intro i
    have e:=congrArg (fun C=>C.head i.castSucc) exact_
    change last_.head i.castSucc=finish.head i.castSucc at e
    rw [both]
    simpa [finish,CounterCode.frame,CounterCode.physical,Cursors.frame,Store.atPC] using e
  · have e:=congrArg (fun C=>C.head (Fin.last k)) exact_
    change last_.head (Fin.last k)=finish.head (Fin.last k) at e
    rw [both]
    simpa [finish,CounterCode.frame,CounterCode.physical,Cursors.frame,Store.atPC] using e
  · intro z j
    have e:=congrArg (fun C=>C.tape (Fin.last k) z j) exact_
    change last_.tape (Fin.last k) z j.castSucc=finish.tape (Fin.last k) z j at e
    rw [both]
    simpa [finish,CounterCode.frame,CounterCode.physical,Cursors.frame,Store.atPC,CounterCode.driver,A,Compact.target] using e

end Paper7.WordSimulation.MultiTape.UnaryLoader
#print axioms Paper7.WordSimulation.MultiTape.UnaryLoader.ordinary
