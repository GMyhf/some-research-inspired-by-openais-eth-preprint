import Paper7.NativeArithmeticClosedPrinter

/-! One fixed machine prints the closed query in polynomial bit time.
Its only source is the actual public parameter/weight-file spelling. -/
namespace Paper7.NativeArithmeticFile.Threshold.Query
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBoolean

theorem closed_dimensions (w n : ℕ) (ps : List (Instruction w)) (N : ℕ)
    (hn : n+w≤N) (hg : ps.length≤N) :
    ∀i,QueryStream.dimensions (values w n ps.length N) (publicFile w n ps) i≤64*(N+1)^2:=by
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change (publicFile w n ps).length≤_
    have h:=(parameters_bound w n ps.length N hn hg).2.2.1
    rw [publicFile,file_length]
    change NativeBoolean.Evaluation.raw w (n+w) ps.length≤_
    nlinarith only [h]
  · simp only [QueryStream.dimensions,extend,Fin.lastCases_castSucc]
    have h:=values_bound w n ps.length N hn hg j
    nlinarith only [h]

theorem closed_printed (C e : ℕ) : ∃A d : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
    n+w≤N→ps.length≤N→∃t,t≤A*(N+1)^d ∧
      QueryStream.Produced header (trailer C e) (values w n ps.length N) (publicFile w n ps) t:=by
  obtain ⟨A,d,actual⟩:=QueryStream.uniform header (trailer C e)
  refine ⟨A*65^d,2*d,?_⟩
  intro w n ps N hn hg
  obtain ⟨t,ht,done⟩:=actual (values w n ps.length N) (publicFile w n ps) (64*(N+1)^2)
    (closed_dimensions w n ps N hn hg)
  refine ⟨t,ht.trans ?_,done⟩
  have small : 64*(N+1)^2+1≤65*(N+1)^2:=by
    have h : 0<(N+1)^2:=by positivity
    omega
  calc
    A*(64*(N+1)^2+1)^d≤A*(65*(N+1)^2)^d:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left small d)
    _=A*65^d*(N+1)^(2*d):=by rw [Nat.mul_pow,←Nat.pow_mul];ac_rfl

theorem closed_length (C e : ℕ) : ∃A d : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
    n+w≤N→ps.length≤N→(closedDescription C e w n ps N).write.length≤A*(N+1)^d:=by
  obtain ⟨A,d,actual⟩:=closed_printed C e
  refine ⟨A,d,?_⟩
  intro w n ps N hn hg
  obtain ⟨t,ht,done⟩:=actual w n ps N hn hg
  have len:=QueryStream.produced_length header (trailer C e) (values w n ps.length N) (publicFile w n ps) t done
  rw [closed_spelling] at len
  exact len.trans ht

#print axioms closed_printed
end Paper7.NativeArithmeticFile.Threshold.Query
