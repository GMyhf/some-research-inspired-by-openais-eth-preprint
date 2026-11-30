import Paper7.NativeBinaryWords
import Paper7.NativeBinaryMultiplyTemplate
import Paper7.NativeBinarySubtractTemplate

/-! Compute the three original modular arithmetic operations in one
fixed record program. Shared scratch lies beyond every result block. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat FinitePrecision CounterCode.Stmt.Emitter

def arithmeticRows (w a b d s : ℕ) : List Row:=
  addRows w a b d s false++subRows w a b (d+w) s++mulRows w w a b (d+3*w) s

def productAt (w d : ℕ) := acc (d+3*w) w w
def arithmeticEnd (w d : ℕ) := productAt w d+w

theorem arithmetic_old (w a b d s : ℕ) (m : ℤ→Bool)
    (ha : a+w≤d) (hb : b+w≤d) (hs : arithmeticEnd w d≤s)
    (j : ℕ) (hj : j<d) : rows 0 m (arithmeticRows w a b d s) j=m j := by
  rw [arithmeticRows,rows_append,rows_append]
  rw [mul_old w w a b (d+3*w) s _ (by omega) (by omega) hs j (by omega)]
  rw [sub_old w a b (d+w) s _ (by omega) (by dsimp [arithmeticEnd,productAt,acc] at hs;nlinarith) j (by omega)]
  exact add_old w a b d s m false ha hb (by dsimp [arithmeticEnd,productAt,acc] at hs;nlinarith) j hj

theorem arithmetic_value (w a b d s : ℕ) (m : ℤ→Bool) (x y : Word w)
    (ha : a+w≤d) (hb : b+w≤d) (hs : arithmeticEnd w d≤s)
    (ax : view m a w=encode w x) (by_ : view m b w=encode w y) :
    let v:=rows 0 m (arithmeticRows w a b d s)
    view v d w=encode w (x+y) ∧ view v (d+2*w) w=encode w (x-y) ∧
    view v (productAt w d) w=encode w (x*y) := by
  let m1:=rows 0 m (addRows w a b d s false)
  let m2:=rows 0 m1 (subRows w a b (d+w) s)
  let m3:=rows 0 m2 (mulRows w w a b (d+3*w) s)
  have cap1 : d+w≤s:=by dsimp [arithmeticEnd,productAt,acc] at hs;nlinarith
  have cap2 : (d+w)+2*w≤s:=by dsimp [arithmeticEnd,productAt,acc] at hs;nlinarith
  have old1 (j : ℕ) (hj : j<d) : m1 j=m j:=add_old w a b d s m false ha hb cap1 j hj
  have old2 (j : ℕ) (hj : j<d+w) : m2 j=m1 j:=sub_old w a b (d+w) s m1 (by omega) cap2 j hj
  have old3 (j : ℕ) (hj : j<d+3*w) : m3 j=m2 j:=mul_old w w a b (d+3*w) s m2 (by omega) (by omega) hs j hj
  have a1 : view m1 a w=encode w x:=(below_view m m1 d a w old1 ha).trans ax
  have b1 : view m1 b w=encode w y:=(below_view m m1 d b w old1 hb).trans by_
  have a2 : view m2 a w=encode w x:=(below_view m1 m2 (d+w) a w old2 (by omega)).trans a1
  have b2 : view m2 b w=encode w y:=(below_view m1 m2 (d+w) b w old2 (by omega)).trans b1
  have plus : view m1 d w=encode w (x+y):=word_add w a b d s m x y ha hb cap1 ax by_
  have minus : view m2 (d+2*w) w=encode w (x-y):=by
    simpa only [show d+w+w=d+2*w by omega] using word_sub w a b (d+w) s m1 x y (by omega) (by omega) cap2 a1 b1
  have times : view m3 (productAt w d) w=encode w (x*y):=word_mul w a b (d+3*w) s m2 x y (by omega) (by omega) hs a2 b2
  have plus2 : view m2 d w=encode w (x+y):=(below_view m1 m2 (d+w) d w old2 le_rfl).trans plus
  have plus3 : view m3 d w=encode w (x+y):=(below_view m2 m3 (d+3*w) d w old3 (by omega)).trans plus2
  have minus3 : view m3 (d+2*w) w=encode w (x-y):=(below_view m2 m3 (d+3*w) (d+2*w) w old3 (by omega)).trans minus
  change view (rows 0 m (arithmeticRows w a b d s)) d w=_ ∧ _
  simpa only [arithmeticRows,rows_append,m1,m2,m3] using And.intro plus3 (And.intro minus3 times)

def arithmeticTemplate (w a b d s : Term k) : Family k:=
  .seq (addTemplate w a b d s false)
  (.seq (subTemplate w a b (d.plus w) s)
    (mulTemplate w w a b (d.plus ((Term.constant 3).times w)) s))

theorem arithmetic_template (w a b d s : Term k) (v : Fin k→ℕ) :
    (arithmeticTemplate w a b d s).rows v=
      arithmeticRows (w.eval v) (a.eval v) (b.eval v) (d.eval v) (s.eval v) := by
  simp only [arithmeticTemplate,Family.rows,add_template,sub_template,mul_template,Term.plus,Term.eval,Bin.eval,Term.times_value]
  simp only [arithmeticRows,List.append_assoc]

#print axioms arithmetic_value
end Paper7.NativeBinary
