import Paper7.AlgebraPermissionLucasProduct
import Paper7.AlgebraPermissionEuclideanSigned
import Paper7.AlgebraPermissionLucasBudget

/-! Compose the actual matrix-power and signed-remainder machines at
the width paid for by the original response and the old edge count. -/
namespace Paper7.PermissionLucasReadResidue
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionLucasBudget PermissionUniversalPath

def levelT (s d h:Term k):=let q:=(Term.constant 3).times d
  ((s.plus (q.times h)).plus q).plus (.constant 3)
def widthT (s d h:Term k):=(levelT s d h).plus (.constant 1)
def xT (s d h base:Term k):=PermissionLucasProduct.output (widthT s d h) base d h
def mT (s d h base:Term k):=PermissionLucasProduct.mpos (widthT s d h) base d
def work (s d h base:Term k):=(xT s d h base).plus (widthT s d h)
def output (s d h base:Term k):=PermissionEuclideanSigned.output (levelT s d h) (work s d h base)
def family (s d h a base:Term k):Family k:=.seq (PermissionLucasProduct.family (widthT s d h) a base d h)
  (PermissionEuclideanSigned.family (levelT s d h) (xT s d h base) (mT s d h base) (work s d h base))

theorem level_value (s d h:Term k) (v:Fin k→ℕ):
    (levelT s d h).eval v=level (s.eval v) (d.eval v) (h.eval v):=by
  simp only [levelT,level,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem computed (s d h a base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (y:ℤ)
    (positive:0<d.eval v) (small:y.natAbs<2^(s.eval v)) (fit:a.eval v+(widthT s d h).eval v≤base.eval v)
    (av:view m (a.eval v) ((widthT s d h).eval v)=encode ((widthT s d h).eval v) (y:Word ((widthT s d h).eval v))):
    let t:=rows 0 m ((family s d h a base).rows v)
    view t ((output s d h base).eval v) ((widthT s d h).eval v)=BitStream.low ((widthT s d h).eval v)
      (((-(seq (d.eval v)).2:ZMod (modulus (d.eval v)))^(h.eval v))*(y:ZMod (modulus (d.eval v)))).val []:=by
  let D:=d.eval v;let H:=h.eval v;let S:=s.eval v;let W:=(widthT s d h).eval v;let Y:=modulus D
  let z:=y*(-(seq D).2)^H
  let t:=rows 0 m ((PermissionLucasProduct.family (widthT s d h) a base d h).rows v)
  obtain ⟨_,dv,xv⟩:=PermissionLucasProduct.computed (widthT s d h) a base d h v m y fit av
  have eqW:W=level S D H+1:=congrArg (·+1) (level_value s d h v)
  obtain ⟨pos,eq⟩:=modulus_eq D positive
  have mv:view t ((mT s d h base).eval v) W=BitStream.low W Y []:=by
    apply dv.trans;rw [eq,Int.cast_natCast,encode_cast]
  have ord:=(PermissionLucasProduct.ordered (widthT s d h) base d h v).2
  have run:=PermissionEuclideanSigned.computed (levelT s d h) (xT s d h base) (mT s d h base) (work s d h base) v t z Y
    pos (by rw [level_value];exact product S D H y small) (by change Y<2^W;rw [eqW];exact modulus_fits S D H) le_rfl
    (ord.trans (Nat.le_add_right ..)) xv mv
  have cast:(z:ZMod Y)= (-(seq D).2:ZMod Y)^H*(y:ZMod Y):=by
    simp only [z,Int.cast_mul,Int.cast_pow,Int.cast_neg,mul_comm]
  dsimp only;rw [family,Family.rows,rows_append];exact run.2.trans (congrArg (fun x:ZMod Y=>BitStream.low W x.val []) cast)

#print axioms computed
end Paper7.PermissionLucasReadResidue
