import Paper7.AlgebraPermissionCoordinateAccumulate
import Paper7.NativeBinarySubtractTemplate
import Paper7.NativeBinaryBitwise

/-! Actual bit rows for one coefficient of the companion recurrence.
The defining coefficient is an operand in the native word memory. -/
namespace Paper7.PermissionCompanionCell
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision

def middle (w d:ℕ):=acc d w w+w
def result (w d:ℕ):=middle w d+w
def cut (w d:ℕ):=middle w d+2*w
def gap (w:ℕ):=3*w*w+3*w+5
def runCell (w top coeff shift d:ℕ):List Row:=
  mulRows w w top coeff d (cut w d)++subRows w shift (acc d w w) (middle w d) (cut w d)

theorem room (w d:ℕ):d+w≤middle w d ∧ d≤result w d ∧ result w d+w≤d+gap w:=by
  simp only [gap,result,middle,acc];omega

theorem effect (w top coeff shift d:ℕ) (m:ℤ→Bool) (ht:top+w≤d) (hc:coeff+w≤d) (hs:shift+w≤d):
    (∀j:ℕ,j<d → rows 0 m (runCell w top coeff shift d) j=m j) ∧
    ∀x c y:Word w,view m top w=encode w x → view m coeff w=encode w c → view m shift w=encode w y →
      view (rows 0 m (runCell w top coeff shift d)) (result w d) w=encode w (y-x*c):=by
  let m1:=rows 0 m (mulRows w w top coeff d (cut w d))
  have mid:d≤middle w d:=by have t:=(room w d).1;omega
  have a:acc d w w+w≤cut w d:=by dsimp only [cut,middle];omega
  have b:middle w d+2*w≤cut w d:=le_rfl
  have c:acc d w w+w≤middle w d:=le_rfl
  have old1:=mul_old w w top coeff d (cut w d) m ht hc a
  have old2:=sub_old w shift (acc d w w) (middle w d) (cut w d) m1 (hs.trans mid) b
  rw [runCell,rows_append];constructor
  · intro j hj;exact (old2 j (hj.trans_le mid)).trans (old1 j hj)
  · intro x v y tx cv sy
    have prod:view m1 (acc d w w) w=encode w (x*v):=word_mul _ _ _ _ _ m _ _ ht hc a tx cv
    exact word_sub _ _ _ _ _ m1 y (x*v) (hs.trans mid) c b ((below_view m m1 d shift w old1 hs).trans sy) prod

def midT (w d:Term h):Term h:=(accTerm d w w).plus w
def outT (w d:Term h):Term h:=(midT w d).plus w
def gapT (w:Term h):Term h:=
  let threeW:Term h:=(Term.constant 3).times w
  ((threeW.times w).plus threeW).plus (.constant 5)
def rowsT (w top coeff shift d:Term h):Family h:=
  let M:=midT w d
  let S:=M.plus ((Term.constant 2).times w)
  .seq (mulTemplate w w top coeff d S) (subTemplate w shift (accTerm d w w) M S)
theorem printed (w top coeff shift d:Term h) (v:Fin h→ℕ):(rowsT w top coeff shift d).rows v=
    runCell (w.eval v) (top.eval v) (coeff.eval v) (shift.eval v) (d.eval v):=by
  simp only [rowsT,Family.rows,mul_template,sub_template,midT,acc_term,Term.plus,Term.eval,Bin.eval,Term.times_value,runCell,cut,middle]

#print axioms effect
#print axioms printed
end Paper7.PermissionCompanionCell
