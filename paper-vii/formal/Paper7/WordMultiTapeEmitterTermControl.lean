import Paper7.WordMultiTapeEmitterTerms

/-! Arithmetic bounds and tests are evaluated by the physical
expression machine before counted iteration or a conditional branch. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def dropBound (k : ℕ) : Fin (k+1)→Fin (k+2):=Fin.lastCases (Fin.last (k+1)) (fun i=>i.castSucc.castSucc)
theorem drop_value (v : Fin k→ℕ) (n j : ℕ) : extend (extend v n) j ∘ dropBound k=extend v j:=by
  funext i;refine Fin.lastCases ?_ (fun i=>?_) i <;> simp [extend,dropBound]

def forBound (bound : Term k) (body : Printer Z (k+1)) : Printer Z k:=
  withTerm bound (loop (Fin.last k) (pull (dropBound k) body))

theorem repeated (bound : Term k) (body : Printer Z (k+1)) (v : Fin k→ℕ) :
    (forBound bound body).text v=(List.range (bound.eval v)).flatMap (fun j=>body.text (extend v j)):=by
  rw [forBound,term_value]
  simp only [loop,parts,pull,extend,Fin.lastCases_last]
  congr 1
  funext j
  exact congrArg body.text (drop_value v _ j)

def zeroTest (key : Term k) (yes no : Printer Z k) : Printer Z k:=
  withTerm key (ifZero (Fin.last k) (pull Fin.castSucc yes) (pull Fin.castSucc no))
theorem tested (key : Term k) (yes no : Printer Z k) (v : Fin k→ℕ) :
    (zeroTest key yes no).text v=if key.eval v=0 then yes.text v else no.text v:=by
  rw [zeroTest,term_value]
  have keep : extend v (key.eval v) ∘ Fin.castSucc=v:=by funext i;simp [extend]
  simp only [ifZero,pull,keep,extend,Fin.lastCases_last]

def ifLE (x y : Term k) (yes no : Printer Z k):=zeroTest (x.minus y) yes no
theorem le_test (x y : Term k) (yes no : Printer Z k) (v : Fin k→ℕ):
    (ifLE x y yes no).text v=if x.eval v≤y.eval v then yes.text v else no.text v:=by
  rw [ifLE,tested];simp only [Term.minus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le]

def ifEq (x y : Term k) (yes no : Printer Z k):=ifLE x y (ifLE y x yes no) no
theorem eq_test (x y : Term k) (yes no : Printer Z k) (v : Fin k→ℕ):
    (ifEq x y yes no).text v=if x.eval v=y.eval v then yes.text v else no.text v:=by
  simp only [ifEq,le_test];split_ifs <;> first | rfl | (exfalso; omega)

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.eq_test
