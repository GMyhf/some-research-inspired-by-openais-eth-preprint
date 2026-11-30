import Paper7.WordMultiTapeCounterCopy

/-! A bounded countdown pays the actual possibly different body time at
each iteration. A unary physical record is printed from a register
without changing its address or either scratch counter. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt

theorem bounded_countdown (i : Fin k) (body : Stmt Z k) (path : ℕ→Store Z k) (n C : ℕ)
    (counter : ∀j,j≤n→(path j).reg i=j)
    (descend : ∀j,j<n→∃t,t≤C ∧ Does body (path (j+1)) t (path j)) :
    ∃t,t≤(1+C)*n+1 ∧ Does (.loop i body) (path n) t (path 0) := by
  induction n with
  | zero=>exact ⟨1,by simp,Does.stop (counter 0 le_rfl)⟩
  | succ n ih=>
    have nz : (path (n+1)).reg i≠0:=by rw [counter _ le_rfl];omega
    obtain ⟨m,hm,rec⟩:=ih (fun j h=>counter j (by omega)) (fun j h=>descend j (by omega))
    obtain ⟨j,hj,body_⟩:=descend n (by omega)
    refine ⟨1+j+m,?_,Does.again nz body_ rec⟩
    rw [Nat.mul_succ];omega

def writeRecord (i d q : Fin k) (op : Guarded.Cmd) : Stmt RecordSource.Sym k :=
  .seq (.emit .begin) (.seq (emitKept i d q .tick) (.emit (.call op)))

theorem written_record (s : Store RecordSource.Sym k) (i d q : Fin k) (op : Guarded.Cmd)
    (id_ : i≠d) (iq : i≠q) (dq : d≠q) (ed : s.reg d=0) (eq : s.reg q=0) :
    Does (writeRecord i d q op) s (10*s.reg i+5)
      {s with out:=s.out++RecordSource.record ⟨s.reg i,op⟩} := by
  let S:Store RecordSource.Sym k:={s with out:=s.out++[.begin]}
  let T:Store RecordSource.Sym k:={S with out:=S.out++List.replicate (s.reg i) .tick}
  have A : Does (.emit .begin) s 1 S:=Does.emit .. 
  have B : Does (emitKept i d q .tick) S (10*s.reg i+3) T:=kept S i d q _ id_ iq dq ed eq
  have C : Does (.emit (.call op)) T 1 {T with out:=T.out++[.call op]}:=Does.emit ..
  have n : 1+(10*s.reg i+3+1)=10*s.reg i+5:=by omega
  simpa only [writeRecord,n,T,S,RecordSource.record,List.append_assoc,List.cons_append,List.nil_append] using
    Does.seq A (Does.seq B C)

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.bounded_countdown
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.written_record
