import Paper7.NativeBinaryArithmeticValues
import Paper7.NativeBinaryFourChoice

/-! A fixed data-driven arithmetic opcode evaluator. It accepts the
actual four-bit opcode field and an arbitrary public literal word. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat FinitePrecision CounterCode.Stmt.Emitter

def opValue (op : Fin 4) (c x y : Word w) : Word w:=four c (x+y) (x-y) (x*y) op

def callRows (w a b literal flags d : ℕ) : List Row:=
  arithmeticRows w a b d (arithmeticEnd w d)++
  selectRows w 4 (four literal d (d+2*w) (productAt w d)) flags (arithmeticEnd w d)

def callOutput (w d : ℕ) := selectedAt (arithmeticEnd w d) w 4

theorem call_old (w a b literal flags d : ℕ) (m : ℤ→Bool)
    (ha : a+w≤d) (hb : b+w≤d) (j : ℕ) (hj : j<d) :
    rows 0 m (callRows w a b literal flags d) j=m j := by
  rw [callRows,rows_append,select_old w 4 _ _ _ _ j (by dsimp [arithmeticEnd,productAt,acc];nlinarith)]
  exact arithmetic_old w a b d (arithmeticEnd w d) m ha hb le_rfl j hj

theorem call_value (w a b literal flags d : ℕ) (m : ℤ→Bool) (op : Fin 4) (c x y : Word w)
    (ha : a+w≤d) (hb : b+w≤d) (hc : literal+w≤d) (hf : flags+4≤d)
    (ax : view m a w=encode w x) (by_ : view m b w=encode w y)
    (cv : view m literal w=encode w c)
    (field : ∀i,i<4 → m (flags+i:ℕ)=decide (i=op.val)) :
    view (rows 0 m (callRows w a b literal flags d)) (callOutput w d) w=encode w (opValue op c x y) := by
  let v:=rows 0 m (arithmeticRows w a b d (arithmeticEnd w d))
  have old (j : ℕ) (hj : j<d) : v j=m j:=arithmetic_old w a b d (arithmeticEnd w d) m ha hb le_rfl j hj
  obtain ⟨plus,minus,times⟩:=arithmetic_value w a b d (arithmeticEnd w d) m x y ha hb le_rfl ax by_
  have literal_ : view v literal w=encode w c:=(below_view m v d literal w old hc).trans cv
  have limits (i : ℕ) (hi : i<4) : four literal d (d+2*w) (productAt w d) i+w≤arithmeticEnd w d:=by
    interval_cases i <;> dsimp [four,arithmeticEnd,productAt,acc] <;> nlinarith
  have encoded (i : ℕ) (hi : i<4) : v (flags+i:ℕ)=decide (i=op.val):=
    (old _ (by omega)).trans (field i hi)
  have source : view v (four literal d (d+2*w) (productAt w d) op.val) w=encode w (opValue op c x y):=by
    fin_cases op
    · exact literal_
    · exact plus
    · exact minus
    · exact times
  have result:=select_value w 4 (four literal d (d+2*w) (productAt w d)) flags
    (arithmeticEnd w d) op.val (opValue op c x y).val v limits
    (by dsimp [arithmeticEnd,productAt,acc];nlinarith) encoded source
  rw [if_pos op.isLt] at result
  simpa only [callRows,rows_append,v,callOutput,encode] using result

def productTerm (w d : Term k) := accTerm (d.plus ((Term.constant 3).times w)) w w
def arithmeticEndTerm (w d : Term k) := (productTerm w d).plus w

theorem product_term (w d : Term k) (v : Fin k→ℕ) :
    (productTerm w d).eval v=productAt (w.eval v) (d.eval v) := by
  simp only [productTerm,acc_term,Term.plus,Term.eval,Bin.eval,Term.times_value]
  rfl

theorem arithmetic_end_term (w d : Term k) (v : Fin k→ℕ) :
    (arithmeticEndTerm w d).eval v=arithmeticEnd (w.eval v) (d.eval v) := by
  simp only [arithmeticEndTerm,Term.plus,Term.eval,Bin.eval,product_term]
  rfl

def callTemplate (w a b literal flags d : Term k) : Family k:=
  .seq (arithmeticTemplate w a b d (arithmeticEndTerm w d))
    (select4Template w literal d (d.plus ((Term.constant 2).times w)) (productTerm w d) flags (arithmeticEndTerm w d))

theorem call_template (w a b literal flags d : Term k) (v : Fin k→ℕ) :
    (callTemplate w a b literal flags d).rows v=
      callRows (w.eval v) (a.eval v) (b.eval v) (literal.eval v) (flags.eval v) (d.eval v) := by
  simp only [callTemplate,Family.rows,arithmetic_template,select4_template,arithmetic_end_term,product_term,
    Term.plus,Term.eval,Bin.eval,Term.times_value]
  rfl

#print axioms call_value
end Paper7.NativeBinary
