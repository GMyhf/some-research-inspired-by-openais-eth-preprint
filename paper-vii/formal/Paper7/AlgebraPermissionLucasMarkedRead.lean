import Paper7.AlgebraPermissionLucasMarkerCut
import Paper7.AlgebraPermissionLucasNativeRead
import Paper7.AlgebraPermissionUniversalMarkedLinear

/-! Read the original marked nominal word. The signed Lucas marker is
generated internally and divided in the integers; the final modular
power uses the stripped original edge count. -/
namespace Paper7.PermissionLucasMarkedRead
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  PermissionLucasNativeRead PermissionUniversalPathRead PermissionUniversalPath

def guard (s d:Term n):=(s.plus (d.times (.constant 6))).plus (.constant 3)
def q (s d h:Term n):=PermissionLucasReadResidue.levelT (guard s d) d h
def width (s d h:Term n):=PermissionLucasReadResidue.widthT (guard s d) d h
def cut (s k d h base b e j:Term n):=PermissionLucasUnshift.output s k (width s d h) (first_ s base b e j)
def after (s k d h base b e j:Term n):=(cut s k d h base b e j).plus (width s d h)
def stripped (s k d h base b e j:Term n):=PermissionLucasMarkerCut.dst (q s d h) (after s k d h base b e j) d
def final_ (s k d h base b e j:Term n):=(stripped s k d h base b e j).plus (width s d h)
def out (s k d h base b e j:Term n):=PermissionLucasReadResidue.output (guard s d) d h (final_ s k d h base b e j)
def program (s k d h a base b e j:Term n):Family n:=
  .seq (.seq (.seq (PermissionLucasPadding.family (pid s) a base b e j)
    (PermissionLucasUnshift.family s k (width s d h) (normal s base b e j) (first_ s base b e j)))
    (PermissionLucasMarkerCut.family (q s d h) (cut s k d h base b e j) (after s k d h base b e j) d))
    (PermissionLucasReadResidue.family (guard s d) d h (stripped s k d h base b e j) (final_ s k d h base b e j))

theorem computed (s k d h a base b e j:Term n) (v:Fin n→ℕ) (m:ℤ→Bool) (word:Word ((pid s).eval v)) (y:ℤ)
    (valid:0<d.eval v)
    (small:2*((2:ℤ)^(k.eval v)*(y*PermissionLucasMarker.value (d.eval v))).natAbs<2^((pid s).eval v))
    (nominal:word=(((padding (b.eval v) (e.eval v) (j.eval v):ℕ):ℤ)*((2:ℤ)^(k.eval v)*(y*PermissionLucasMarker.value (d.eval v))):ℤ))
    (fit:a.eval v+(pid s).eval v≤base.eval v)
    (raw:view m (a.eval v) ((pid s).eval v)=encode ((pid s).eval v) word):
    let w:=(width s d h).eval v
    let t:=rows 0 m ((program s k d h a base b e j).rows v)
    view t ((out s k d h base b e j).eval v) w=BitStream.low w
      (PermissionUniversalMarkedLinear.read ((pid s).eval v) (d.eval v) (k.eval v) (b.eval v) (e.eval v) (j.eval v) (h.eval v) word) []:=by
  let S:=s.eval v;let K:=k.eval v;let D:=d.eval v;let H:=h.eval v;let B:=b.eval v;let E:=e.eval v;let J:=j.eval v
  let p:=S+1;let f:=PermissionLucasMarker.value D;let z:=(2:ℤ)^K*(y*f)
  let W:=width s d h;let Q:=q s d h;let G:=guard s d
  let t:=rows 0 m ((PermissionLucasPadding.family (pid s) a base b e j).rows v)
  let u:=rows 0 t ((PermissionLucasUnshift.family s k W (normal s base b e j) (first_ s base b e j)).rows v)
  let l:=rows 0 u ((PermissionLucasMarkerCut.family Q (cut s k d h base b e j) (after s k d h base b e j) d).rows v)
  have guard_:G.eval v=S+D*6+3:=by simp only [G,guard,Term.plus,Term.times_value,Term.eval,Bin.eval];rfl
  have level_:Q.eval v=PermissionLucasBudget.level (G.eval v) D H:=PermissionLucasReadResidue.level_value G d h v
  obtain ⟨fs,fy⟩:=PermissionLucasBudget.shifted S K (y*f) small
  have nonzero_:f≠0:=PermissionLucasMarker.nonzero_ _ valid
  have yn:y.natAbs<2^S:=by
    have ge:=Nat.le_mul_of_pos_right y.natAbs (Int.natAbs_pos.mpr nonzero_)
    rw [Int.natAbs_mul] at fy;exact ge.trans_lt fy
  have grow:S≤Q.eval v ∧ 6*D+1<Q.eval v:=by rw [level_,guard_];unfold PermissionLucasBudget.level;omega
  have data:word=((padding B E J:ℕ):Word p)*(z:Word p):=by rw [nominal,Int.cast_mul,Int.cast_natCast]
  have one:=PermissionLucasPadding.computed (pid s) a base b e j v m (z:Word p) fit (raw.trans (congrArg (encode p) data))
  have two:=PermissionLucasUnshift.computed s k W (normal s base b e j) (first_ s base b e j) v t (y*f) fs le_rfl one.2
  have three:=PermissionLucasMarkerCut.computed Q (cut s k d h base b e j) (after s k d h base b e j) d v u y valid grow.2
    (fy.trans_le (Nat.pow_le_pow_right (by decide) grow.1)) le_rfl two.2
  have last:=PermissionLucasReadResidue.computed G d h (stripped s k d h base b e j) (final_ s k d h base b e j) v l y valid
    (yn.trans_le (Nat.pow_le_pow_right (by decide) (by rw [guard_];omega))) le_rfl three.2
  have answer:PermissionUniversalMarkedLinear.read p D K B E J H word=
      (((-(seq D).2:ZMod (modulus D))^H)*(y:ZMod (modulus D))).val:=by
    rw [PermissionUniversalMarkedLinear.read,nominal,clear p K B E J (y*f) small]
    change (((-(seq D).2:ZMod (modulus D))^H)*((y*f/f:ℤ):ZMod (modulus D))).val=_
    rw [Int.mul_ediv_cancel _ nonzero_]
  dsimp only;simp only [program,Family.rows,rows_append]
  exact last.trans (congrArg (fun j:ℕ=>BitStream.low (W.eval v) j []) answer.symm)

#print axioms computed
end Paper7.PermissionLucasMarkedRead
