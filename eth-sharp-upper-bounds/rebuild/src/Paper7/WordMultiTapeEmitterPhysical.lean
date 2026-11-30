import Paper7.WordMultiTapeEmitterLoop
import Paper7.WordMultiTapeUnaryProgram

/-! A single fixed ordinary machine for every finite loop printer.
The bounds are supplied as finite unary input words at zero heads.
The initial scratch words have length zero. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def source (k d : ℕ) (i : Fin k) : Fin (k+d):=⟨i.val,by have:=i.isLt;omega⟩
def workspace (k d : ℕ) : Space (k+d) d:=⟨k,le_rfl⟩
def rawValues (d : ℕ) (v : Fin k→ℕ) (i : Fin (k+d)) : ℕ:=if h:i.val<k then v ⟨i.val,h⟩ else 0
def sourceCode (P : Printer Z k):=P.stmt (source k P.scratch) (workspace k P.scratch)

theorem input_at (v : Fin k→ℕ) (d : ℕ) : rawValues d v ∘ source k d=v:=by
  funext i;simp [rawValues,source,i.isLt]

theorem costed (P : Printer Z k) (v : Fin k→ℕ) (N : ℕ) (bound : ∀i,v i≤N) :
    ∃t,t≤P.fee.eval N ∧ Does (sourceCode P) ⟨rawValues P.scratch v,[]⟩ t ⟨rawValues P.scratch v,P.text v⟩:=by
  let s : Store Z (k+P.scratch):=⟨rawValues P.scratch v,[]⟩
  have outer : Before (source k P.scratch) (workspace k P.scratch):=fun i=>i.isLt
  have clean : Clear s (workspace k P.scratch):=by
    intro i;change (if h:k+i.val<k then v ⟨k+i.val,h⟩ else 0)=0;simp
  have limits : Limited s (source k P.scratch) N:=by
    intro i;change (rawValues P.scratch v ∘ source k P.scratch) i≤N;rw [input_at];exact bound i
  obtain ⟨t,ht,run_⟩:=P.run _ _ s N outer clean limits
  change Does (sourceCode P) s t (write s (P.text (rawValues P.scratch v ∘ source k P.scratch))) at run_
  rw [input_at] at run_
  exact ⟨t,ht,run_⟩

theorem ordinary (P : Printer Z k) (digits : Z→Fin (b+1)→Bool) (blank : Z)
    (zero : digits blank=fun _=>false) (v : Fin k→ℕ) (N : ℕ) (bound : ∀i,v i≤N) :
    ∃t,t≤N+P.fee.eval N+2 ∧
      let M:=UnaryLoader.fromUnary (sourceCode P) digits blank
      let C:=MultiTape.run M (UnaryLoader.input (sourceCode P) (rawValues P.scratch v)) t
      (∀i,C.head i.castSucc=(rawValues P.scratch v i:ℤ)) ∧
      C.head (Fin.last (k+P.scratch))=((P.text v).length:ℤ) ∧
      (∀z j,C.tape (Fin.last (k+P.scratch)) z j.castSucc=digits (Streaming.sym blank (P.text v) z) j) ∧
      M.table[code (read C)]=none:=by
  obtain ⟨u,hu,run_⟩:=costed P v N bound
  have limits (i : Fin (k+P.scratch)) : rawValues P.scratch v i≤N:=by
    unfold rawValues;split
    next h=>apply bound
    next h=>omega
  obtain ⟨t,ht,h⟩:=UnaryLoader.ordinary digits blank zero _ N limits run_
  exact ⟨t,by omega,h⟩

theorem uniform_cost (P : Printer Z k) : ∃C d : ℕ,∀N,N+P.fee.eval N+2≤C*(N+1)^d:=
  (Fee.add (.add .input P.fee) (.fixed 2)).polynomial

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.ordinary
