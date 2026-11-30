import Paper7.AlgebraPermissionUniversalSignedInit
import Paper7.AlgebraPermissionUniversalSignedDigits

/-! Complete physical signed decoder on its actual big-endian returned
word and actual little-endian modulus block. It discards the k low
bits and writes the unique nonnegative residue in the accumulator. -/
namespace Paper7.PermissionUniversalSignedRunner
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionUniversalDigits PermissionUniversalSignedDigits FinitePrecision

def code (w a f b d n:ℕ):List Row:=
  PermissionUniversalSignedInit.code w a f b d++PermissionUniversalDigits.code w a (f+1) b d n

theorem agree {t u:ℕ→Bool} (x n:ℕ) (same:∀i,i<n→t i=u i):digitsValue t x n=digitsValue u x n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [digitsValue,digitsValue,ih (fun i hi=>same i (by omega)),same n (by omega)]

theorem value (w a f b d k n q:ℕ) (m:ℤ→Bool) (z:Word (k+n+1)) (ha:a+(w+1)≤d) (hb:b+(w+1)≤a)
    (below:f+(n+1)≤a) (hq:0<q) (room:2*q≤2^w) (strict:z.val≠2^(k+n))
    (bq:view m b (w+1)=BitStream.low (w+1) q [])
    (sign:m f=z.val.testBit (k+n)) (incomingBits:∀i,i<n→m (f+1+i:ℕ)=incoming z.val k n i):
    view (rows 0 m (code w a f b d n)) a (w+1)=BitStream.low (w+1) ((z.valMinAbs/(2:ℤ)^k)%(q:ℤ)).toNat []:=by
  let v:=rows 0 m (PermissionUniversalSignedInit.code w a f b d)
  have prev:=PermissionUniversalSignedInit.old w a f b d m ha hb
  have qv:view v b (w+1)=BitStream.low (w+1) q []:=(below_view m v a b (w+1) prev hb).trans bq
  have qfit:q<2^(w+1):=by rw [pow_succ];omega
  have ini:=PermissionUniversalSignedInit.value w a f b d q m ha hb (by omega) hq qfit bq
  let x:=start q (z.val.testBit (k+n))
  have lim:x<q:=by dsimp [x,start];split <;> omega
  have state:view v a (w+1)=BitStream.low (w+1) (x%q) []:=by rw [Nat.mod_eq_of_lt lim];rw [sign] at ini;exact ini
  have iter:=PermissionUniversalDigits.value w a (f+1) b d n x q v hq ha hb (by omega) room state qv
  have same (i:ℕ) (hi:i<n):v (f+1+i:ℕ)=incoming z.val k n i:=(prev _ (by omega)).trans (incomingBits i hi)
  rw [code,rows_append]
  change view (rows 0 v _) _ _=_
  rw [iter,agree x n same]
  have result:=PermissionUniversalSignedDigits.center k n q z hq strict
  exact congrArg (fun z:ℤ=>BitStream.low (w+1) z.toNat []) result

def template (w a f b d n:Term j):Family j:=.seq (PermissionUniversalSignedInit.template w a f b d)
  (PermissionUniversalDigits.template w a (f.plus (.constant 1)) b d n)

theorem generated (w a f b d n:Term j) (v:Fin j→ℕ):
    (template w a f b d n).rows v=code (w.eval v) (a.eval v) (f.eval v) (b.eval v) (d.eval v) (n.eval v):=by
  simp only [template,Family.rows,PermissionUniversalSignedInit.generated,PermissionUniversalDigits.generated,code,Term.plus,Term.eval,Bin.eval]

#print axioms value
#print axioms generated
end Paper7.PermissionUniversalSignedRunner
