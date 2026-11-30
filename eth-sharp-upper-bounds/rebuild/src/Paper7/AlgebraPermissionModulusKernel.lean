import Paper7.AlgebraPermissionModulusTest
import Paper7.AlgebraPermissionModulusFactor

/-! Actual variable-width polynomial convolution cells, including
the leading monic bit and all out-of-range coefficients. The wider
enumeration bank may be reused for different degree trials. -/
namespace Paper7.PermissionModulusKernel
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter PermissionModulusPredicate
  PermissionModulusFold PermissionModulusTest PermissionModulusFactor
def limited (D e a k:Term h):Test h:=
  .branch ((k.plus (.constant 1)).minus e) (.constant 0) (digitT D a k) (.fixed false)
def targetT (D e p k:Term h):Test h:=.branch k e (.fixed true) (limited D e p k)
def termT (D e a b k i:Term h):Test h:=.binary (· && ·) (limited D e a i) (limited D e b (k.minus i))
def productT (D e a b k:Term h):Test h:=.sweep (k.plus (.constant 1)) Bool.xor false
  (termT D.up e.up a.up b.up k.up index)
def positiveT (D e a:Term h):Test h:=.sweep e (· || ·) false
  (.branch index (.constant 0) (.fixed false) (digitT D.up a.up index))

theorem low (D e a k:Term h) (v:Fin h→ℕ) {Q:ℕ} (raw:ℤ→Bool) (data:Data (D.eval v) Q raw)
    (width:e.eval v≤D.eval v) (ok:a.eval v<Q):Correct (limited D e a k) v (PermissionModulusDigits.dest (D.eval v) Q) raw
      (PermissionModulusFactor.digit (e.eval v) (a.eval v) (k.eval v)):=by
  unfold limited;apply branch
  · intro test;change k.eval v+1-e.eval v=0 at test
    have small:k.eval v<e.eval v:=by omega
    simpa only [PermissionModulusFactor.digit,if_pos small,if_pos (small.trans_le width)] using PermissionModulusTest.digit D a k v Q raw data ok
  · intro test;change k.eval v+1-e.eval v≠0 at test
    have large:¬k.eval v<e.eval v:=by omega
    simpa only [PermissionModulusFactor.digit,if_neg large] using yes false v (PermissionModulusDigits.dest (D.eval v) Q) raw

theorem target (D e p k:Term h) (v:Fin h→ℕ) {Q:ℕ} (raw:ℤ→Bool) (data:Data (D.eval v) Q raw)
    (width:e.eval v≤D.eval v) (ok:p.eval v<Q):Correct (targetT D e p k) v (PermissionModulusDigits.dest (D.eval v) Q) raw
      (targetBit (e.eval v) (p.eval v) (k.eval v)):=by
  apply branch
  · intro eq;simpa only [targetBit,if_pos eq] using yes true v (PermissionModulusDigits.dest (D.eval v) Q) raw
  · intro eq;simpa only [targetBit,if_neg eq] using low D e p k v raw data width ok

theorem product (D e a b k:Term h) (v:Fin h→ℕ) {Q:ℕ} (raw:ℤ→Bool) (data:Data (D.eval v) Q raw)
    (width:e.eval v≤D.eval v) (ha:a.eval v<Q) (hb:b.eval v<Q):Correct (productT D e a b k) v (PermissionModulusDigits.dest (D.eval v) Q) raw
      (productBit (e.eval v) (a.eval v) (b.eval v) (k.eval v)):=by
  apply sweep
  intro i _
  let u:=extend v i
  have data':Data (D.up.eval u) Q raw:=by simpa only [u,Term.lifted] using data
  have fit:e.up.eval u≤D.up.eval u:=by simpa only [u,Term.lifted] using width
  have A:=low D.up e.up a.up index u raw data' fit (by simpa only [u,Term.lifted] using ha)
  have B:=low D.up e.up b.up (k.up.minus index) u raw data' fit (by simpa only [u,Term.lifted] using hb)
  simpa only [termT,u,Term.lifted,idx,Term.minus,Term.eval,Bin.eval,PermissionModulusTest.index,extend,Fin.lastCases_last]
    using PermissionModulusTest.pair (· && ·) A B

theorem degree (D e a:Term h) (v:Fin h→ℕ) {Q:ℕ} (raw:ℤ→Bool) (data:Data (D.eval v) Q raw)
    (width:e.eval v≤D.eval v) (ok:a.eval v<Q):Correct (positiveT D e a) v (PermissionModulusDigits.dest (D.eval v) Q) raw
      (positive (e.eval v) (a.eval v)):=by
  apply sweep;intro i hi
  apply branch
  · intro eq;simp only [idx,Term.eval] at eq
    simpa only [eq,lt_self_iff_false,decide_false,Bool.false_and] using yes false (extend v i) (PermissionModulusDigits.dest (D.eval v) Q) raw
  · intro ne;simp only [idx,Term.eval] at ne;have pos : 0 < i := by omega
    have got:=PermissionModulusTest.digit D.up a.up index (extend v i) Q raw (by simpa only [Term.lifted] using data)
      (by simpa only [Term.lifted] using ok)
    simpa only [Term.lifted,idx,if_pos (hi.trans_le width),pos,decide_true,Bool.true_and] using got
#print axioms product
#print axioms degree
end Paper7.PermissionModulusKernel
