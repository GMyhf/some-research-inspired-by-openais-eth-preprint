import Paper7.AlgebraPermissionLucasPadding
import Paper7.AlgebraPermissionLucasUnshift
import Paper7.AlgebraPermissionLucasReadResidue

/-! From the complete native word, the same RAM execution cancels the
odd factors, extracts the exact signed dyadic quotient, constructs the
Lucas modulus, and computes the canonical count residue. -/
namespace Paper7.PermissionLucasNativeRead
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionUniversalPathRead PermissionUniversalPath

def pid (s:Term n):=s.plus (.constant 1)
def normal (s base b e j:Term n):=PermissionLucasPadding.output (pid s) base b e j
def first_ (s base b e j:Term n):=(normal s base b e j).plus (pid s)
def center (s k d h base b e j:Term n):=PermissionLucasUnshift.output s k
  (PermissionLucasReadResidue.widthT s d h) (first_ s base b e j)
def next_ (s k d h base b e j:Term n):=(center s k d h base b e j).plus (PermissionLucasReadResidue.widthT s d h)
def output (s k d h base b e j:Term n):=PermissionLucasReadResidue.output s d h (next_ s k d h base b e j)
def family (s k d h a base b e j:Term n):Family n:=
  let w:=PermissionLucasReadResidue.widthT s d h
  .seq (.seq (PermissionLucasPadding.family (pid s) a base b e j)
    (PermissionLucasUnshift.family s k w (normal s base b e j) (first_ s base b e j)))
    (PermissionLucasReadResidue.family s d h (center s k d h base b e j) (next_ s k d h base b e j))

theorem computed (s k d h a base b e j:Term n) (v:Fin n→ℕ) (m:ℤ→Bool) (word:Word ((pid s).eval v)) (y:ℤ)
    (valid:0<d.eval v) (small:2*((2:ℤ)^(k.eval v)*y).natAbs<2^((pid s).eval v))
    (nominal:word=(((padding (b.eval v) (e.eval v) (j.eval v):ℕ):ℤ)*((2:ℤ)^(k.eval v)*y):ℤ))
    (fit:a.eval v+(pid s).eval v≤base.eval v)
    (raw:view m (a.eval v) ((pid s).eval v)=encode ((pid s).eval v) word):
    let w:=(PermissionLucasReadResidue.widthT s d h).eval v
    let t:=rows 0 m ((family s k d h a base b e j).rows v)
    view t ((output s k d h base b e j).eval v) w=BitStream.low w
      (PermissionUniversalPathRead.read ((pid s).eval v) (d.eval v) (k.eval v) (b.eval v) (e.eval v) (j.eval v) (h.eval v) word) []:=by
  let S:=s.eval v;let K:=k.eval v;let D:=d.eval v;let H:=h.eval v;let B:=b.eval v;let E:=e.eval v;let J:=j.eval v;let p:=S+1
  let w:=PermissionLucasReadResidue.widthT s d h;let z:=(2:ℤ)^K*y
  let t:=rows 0 m ((PermissionLucasPadding.family (pid s) a base b e j).rows v)
  let u:=rows 0 t ((PermissionLucasUnshift.family s k w (normal s base b e j) (first_ s base b e j)).rows v)
  obtain ⟨fs,fy⟩:=PermissionLucasBudget.shifted S K y small
  have obs:word=((padding B E J:ℕ):Word p)*(z:Word p):=by rw [nominal,Int.cast_mul,Int.cast_natCast]
  have one:=PermissionLucasPadding.computed (pid s) a base b e j v m (z:Word p) fit (raw.trans (congrArg (encode p) obs))
  have two:=PermissionLucasUnshift.computed s k w (normal s base b e j) (first_ s base b e j) v t y fs le_rfl one.2
  have last:=PermissionLucasReadResidue.computed s d h (center s k d h base b e j) (next_ s k d h base b e j) v u y valid fy le_rfl two.2
  have answer:PermissionUniversalPathRead.read p D K B E J H word=
      (((-(seq D).2:ZMod (modulus D))^H)*(y:ZMod (modulus D))).val:=by
    rw [PermissionUniversalPathRead.read,nominal,clear p K B E J y small]
  dsimp only;simp only [family,Family.rows,rows_append];exact last.trans (congrArg (fun q:ℕ=>BitStream.low (w.eval v) q []) answer.symm)

#print axioms computed
end Paper7.PermissionLucasNativeRead
