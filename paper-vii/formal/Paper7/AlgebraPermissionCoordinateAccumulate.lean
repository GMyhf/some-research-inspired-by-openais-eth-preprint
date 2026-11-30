import Paper7.NativeBinaryWords
import Paper7.NativeBinaryMultiplyTemplate
import Paper7.WordMultiTapeUniformFamily

/-! One physical multiply-multiply-add on four actual word windows.
All operands and the old partial sum remain in the prefix. Both multipliers
read their operands from the tape, including the structure coefficient. -/
namespace Paper7.PermissionCoordinateAccumulate
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision

def stride (w:ℕ):ℕ:=3*w*w+w+1
def upper (d w j:ℕ):ℕ:=d+j*stride w
def destination (w d:ℕ):=upper d w 3

def step (w a b c d:ℕ):List Row:=
  mulRows w w a b (upper d w 1) (upper d w 4)++
  mulRows w w (acc (upper d w 1) w w) c (upper d w 2) (upper d w 4)++
  addRows w (acc (upper d w 2) w w) d (upper d w 3) (upper d w 4) false

theorem bounds (w d:ℕ) (i:ℕ):acc (upper d w i) w w+w≤upper d w (i+1) ∧
    upper d w i+w≤upper d w (i+1) ∧ upper d w i≤upper d w (i+1):=by
  simp only [upper,acc,stride,Nat.add_mul,one_mul];constructor <;> omega

theorem effect (w a b c d:ℕ) (m:ℤ→Bool) (ha:a+w≤d) (hb:b+w≤d) (hc:c+w≤d):
    (∀j:ℕ,j<upper d w 1→ rows 0 m (step w a b c d) j=m j) ∧
    ∀x y z s:Word w,view m a w=encode w x → view m b w=encode w y →
      view m c w=encode w z → view m d w=encode w s →
      view (rows 0 m (step w a b c d)) (destination w d) w=encode w (s+(x*y)*z):=by
  have h0:=bounds w d 0;have h1:=bounds w d 1;have h2:=bounds w d 2;have h3:=bounds w d 3
  simp only [upper,zero_mul,Nat.add_zero] at h0
  let d1:=upper d w 1;let d2:=upper d w 2;let d3:=upper d w 3;let s0:=upper d w 4
  let m1:=rows 0 m (mulRows w w a b d1 s0)
  let m2:=rows 0 m1 (mulRows w w (acc d1 w w) c d2 s0)
  have q0:d+w≤d1:=h0.2.1
  have q1:acc d1 w w+w≤d2:=h1.1
  have q2:acc d2 w w+w≤d3:=h2.1
  have q3:d3+w≤s0:=h3.2.1
  have ds1:d1≤d2:=h1.2.2
  have ds2:d2≤d3:=h2.2.2
  have o1:∀j:ℕ,j<d1→m1 j=m j:=mul_old w w a b d1 s0 m (by omega) (by omega) (by omega)
  have o2:∀j:ℕ,j<d2→m2 j=m1 j:=mul_old w w (acc d1 w w) c d2 s0 m1 q1 (by omega) (by omega)
  have o3:=add_old w (acc d2 w w) d d3 s0 m2 false q2 (by omega) q3
  rw [step,rows_append,rows_append]
  constructor
  · intro j hj;exact (o3 j (by change j<d1 at hj;omega)).trans ((o2 j (by change j<d1 at hj;omega)).trans (o1 j hj))
  · intro x y z s ax by_ cz ds
    have v1:view m1 (acc d1 w w) w=encode w (x*y):=word_mul w a b d1 s0 m x y (by omega) (by omega) (by omega) ax by_
    have v2:view m2 (acc d2 w w) w=encode w ((x*y)*z):=word_mul w (acc d1 w w) c d2 s0 m1 _ z q1 (by omega)
      (by omega) v1 ((below_view m m1 d1 c w o1 (by omega)).trans cz)
    have v3:view m2 d w=encode w s:=(below_view m1 m2 d2 d w o2 (by omega)).trans ((below_view m m1 d1 d w o1 q0).trans ds)
    rw [add_comm s];exact word_add w (acc d2 w w) d d3 s0 m2 _ s q2 (by omega) q3 v2 v3

def strideT (w:Term k):Term k:=((((Term.constant 3).times w).times w).plus w).plus (.constant 1)
def upperT (d w:Term k) (i:ℕ):Term k:=d.plus ((Term.constant i).times (strideT w))
def stepT (w a b c d:Term k):Family k:=
  let d1:=upperT d w 1;let d2:=upperT d w 2;let d3:=upperT d w 3;let s:=upperT d w 4
  .seq (mulTemplate w w a b d1 s) (.seq (mulTemplate w w (accTerm d1 w w) c d2 s)
    (addTemplate w (accTerm d2 w w) d d3 s false))

theorem term (w a b c d:Term k) (v:Fin k→ℕ):
    (stepT w a b c d).rows v=step (w.eval v) (a.eval v) (b.eval v) (c.eval v) (d.eval v):=by
  simp only [stepT,Family.rows,mul_template,add_template,acc_term,upperT,strideT,Term.plus,Term.eval,Bin.eval,
    Term.times_value,step,upper,stride,List.append_assoc]

#print axioms effect
#print axioms term
end Paper7.PermissionCoordinateAccumulate
