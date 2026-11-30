import Paper7.AlgebraPermissionRightMarkedCut
import Paper7.AlgebraPermissionLucasUnshift
import Paper7.AlgebraPermissionLucasBudget
import Paper7.AlgebraPermissionEuclideanSigned

/-! The full response is extended with its actual sign, shifted, divided
by the internally generated nonzero marker in the integers, and only
then reduced modulo the positive Pascal modulus. -/
namespace Paper7.PermissionRightMarkedRead
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
def p (s:Term n):=s.plus (.constant 1)
def level (s L:Term n):=(s.plus (L.times (.constant 8))).plus (.constant 3)
def width (s L:Term n):=p (level s L)
def cut (s L k base:Term n):=PermissionLucasUnshift.output s k (width s L) base
def stage (s L k base:Term n):=(cut s L k base).plus (width s L)
def num (s L k base:Term n):=PermissionRightMarkedCut.quotient (level s L) L (stage s L k base)
def mod_ (s L k base:Term n):=PermissionRightMarkedCut.modulus (level s L) L (stage s L k base)
def next_ (s L k base:Term n):=(num s L k base).plus (width s L)
def output (s L k base:Term n):=PermissionEuclideanSigned.output (level s L) (next_ s L k base)
def program (s L k a base:Term n):Family n:=
  .seq (.seq (PermissionLucasUnshift.family s k (width s L) a base)
    (PermissionRightMarkedCut.program (level s L) (cut s L k base) L (stage s L k base)))
    (PermissionEuclideanSigned.family (level s L) (num s L k base) (mod_ s L k base) (next_ s L k base))

theorem computed (s L k a base:Term n) (v:Fin n→ℕ) (m:ℤ→Bool) (i:ℕ) (y:ℤ)
    (mesh:L.eval v=2^i) (small:2*((2:ℤ)^(k.eval v)*(y*PermissionRightMarkerFactor.marker i)).natAbs<2^((p s).eval v))
    (fit:a.eval v+(p s).eval v≤base.eval v)
    (raw:view m (a.eval v) ((p s).eval v)=encode ((p s).eval v) (((2:ℤ)^(k.eval v)*(y*PermissionRightMarkerFactor.marker i):ℤ):Word ((p s).eval v))):
    let w:=(width s L).eval v;let t:=rows 0 m ((program s L k a base).rows v)
    view t ((output s L k base).eval v) w=BitStream.low w (y:ZMod (PermissionUniversalDecode.modulus i)).val []:=by
  let S:=s.eval v;let K:=k.eval v;let Q:=level s L;let W:=width s L;let q:=PermissionUniversalDecode.modulus i
  let f:=PermissionRightMarkerFactor.marker i
  let t:=rows 0 m ((PermissionLucasUnshift.family s k W a base).rows v)
  let u:=rows 0 t ((PermissionRightMarkedCut.program Q (cut s L k base) L (stage s L k base)).rows v)
  have lev:Q.eval v=S+2^i*8+3:=by simp only [Q,level,Term.plus,Term.times_value,Term.eval,Bin.eval,mesh];rfl
  have wide:W.eval v=Q.eval v+1:=rfl
  obtain ⟨fs,fy⟩:=PermissionLucasBudget.shifted S K (y*f) small
  have yn:y.natAbs<2^S:=by
    have ge:=Nat.le_mul_of_pos_right y.natAbs (Int.natAbs_pos.mpr (PermissionRightMarkerFactor.nonzero_ i))
    rw [Int.natAbs_mul] at fy;exact ge.trans_lt fy
  have relax:2^S≤2^(Q.eval v):=Nat.pow_le_pow_right (by decide) (by omega)
  have value:=PermissionLucasUnshift.computed s k W a base v m (y*f) fs fit raw
  have result:=PermissionRightMarkedCut.computed Q (cut s L k base) L (stage s L k base) v t i y mesh
    (by omega) (fy.trans_le relax) le_rfl value.2
  have qbound:q<2^(W.eval v):=by
    have ub:(PermissionUniversalDecode.modulus i)≤2^(2*2^i):=by
      simpa only [PermissionUniversalDecode.modulus,Nat.add_comm 1] using (PermissionUniversalDecode.sizes i).2
    exact ub.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have natbits:encode (W.eval v) (q:Word (W.eval v))=BitStream.low (W.eval v) q []:=by
    simp only [encode,ZMod.val_natCast,Nat.mod_eq_of_lt qbound]
  have loc:=PermissionRightMarkedCut.later Q L (stage s L k base) v
  have ret:=PermissionEuclideanSigned.computed Q (num s L k base) (mod_ s L k base) (next_ s L k base) v u y q
    (Nat.succ_pos _) (yn.trans_le relax) qbound le_rfl (loc.trans (Nat.le_add_right ..))
    result.2 (result.1.trans natbits)
  dsimp only;rw [program,Family.rows,Family.rows,rows_append,rows_append]
  exact ret.2

#print axioms computed
end Paper7.PermissionRightMarkedRead
