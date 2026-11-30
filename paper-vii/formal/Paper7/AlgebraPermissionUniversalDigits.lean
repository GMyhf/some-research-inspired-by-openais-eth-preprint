import Paper7.AlgebraPermissionUniversalShift
import Paper7.WordMultiTapeUniformFamily

/-! One bounded counter loop reads a big-endian block and updates the
same real remainder register. Its invariant uses the original source
bits and the original public modulus word at every iteration. -/
namespace Paper7.PermissionUniversalDigits
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def digitsValue (bit:ℕ→Bool) (x:ℕ):ℕ→ℕ
  | 0=>x
  | n+1=>2*digitsValue bit x n+(bit n).toNat

def code (w a first b d n:ℕ):List Row:=
  (List.range n).flatMap (fun i=>PermissionUniversalShift.stage w a (first+i) b d)

theorem succ (w a first b d n:ℕ):code w a first b d (n+1)=
    code w a first b d n++PermissionUniversalShift.stage w a (first+n) b d:=by
  simp [code,List.range_succ]

theorem old (w a first b d n:ℕ) (m:ℤ→Bool) (ha:a+(w+1)≤d) (j:ℕ) (hj:j<a):
    rows 0 m (code w a first b d n) j=m j:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [succ,rows_append,PermissionUniversalShift.old _ _ _ _ _ _ ha j hj,ih]

theorem value (w a first b d n x q:ℕ) (m:ℤ→Bool) (positive:0<q) (ha:a+(w+1)≤d)
    (hb:b+(w+1)≤a) (data:first+n≤a) (room:2*q≤2^w)
    (ax:view m a (w+1)=BitStream.low (w+1) (x%q) [])
    (bq:view m b (w+1)=BitStream.low (w+1) q []):
    view (rows 0 m (code w a first b d n)) a (w+1)=
      BitStream.low (w+1) (digitsValue (fun j=>m (first+j:ℕ)) x n%q) []:=by
  induction n with
  | zero=>exact ax
  | succ n ih=>
    let v:=rows 0 m (code w a first b d n)
    let y:=digitsValue (fun j=>m (first+j:ℕ)) x n
    have yv:view v a (w+1)=BitStream.low (w+1) (y%q) []:=ih (by omega)
    have same (j:ℕ) (hj:j<a):v j=m j:=old w a first b d n m ha j hj
    have qv: view v b (w+1)=BitStream.low (w+1) q []:=(below_view m v a b (w+1) same hb).trans bq
    have go:=PermissionUniversalShift.value w a (first+n) b d (y%q) q v ha (by omega) (Nat.mod_lt _ positive) room yv qv
    rw [succ,rows_append]
    change view (rows 0 v _) _ _=_
    rw [go,same _ (by omega),digitsValue]
    congr 1
    change (2*(y%q)+_)%q=(2*y+_)%q
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

def template (w a first b d n:Term k):Family k:=.each n (PermissionUniversalShift.template w.up a.up
  (first.up.plus (.var (Fin.last k))) b.up d.up)

theorem generated (w a first b d n:Term k) (v:Fin k→ℕ):
    (template w a first b d n).rows v=code (w.eval v) (a.eval v) (first.eval v) (b.eval v) (d.eval v) (n.eval v):=by
  simp only [template,Family.rows,code,PermissionUniversalShift.generated,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]

#print axioms value
#print axioms generated
end Paper7.PermissionUniversalDigits
