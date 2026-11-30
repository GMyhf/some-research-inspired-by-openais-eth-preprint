import Paper7.AlgebraPermissionEuclideanComplement
import Paper7.AlgebraPermissionGaussianNegate

/-! Signed integer reduction by an arbitrary actual positive modulus.
The original sign chooses between the canonical magnitude remainder
and its modular complement, including the exact-zero case. -/
namespace Paper7.PermissionEuclideanSigned
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionGaussianNegate (oT endT)

def W (k:Term n):=k.plus (.constant 1)
def first_ (k base:Term n):=endT (W k) base
def r (k base:Term n):=PermissionEuclideanSweep.output (W k) (first_ k base)
def second (k base:Term n):=(r k base).plus (W k)
def c (k base:Term n):=PermissionEuclideanComplement.output (W k) (second k base)
def end_ (k base:Term n):=(c k base).plus (W k)
def output (k base:Term n):=(end_ k base).plus ((Term.constant 2).times (W k))
def family (k a b base:Term n):Family n:=
  let w:=W k;let flag:=a.plus k
  .seq (.seq (.seq (PermissionGaussianNegate.emit w a flag base)
    (PermissionDivisionPrinter.emitter w (oT w base) b (first_ k base)))
    (PermissionEuclideanComplement.family w (r k base) b (second k base)))
    (muxTemplate w (c k base) (r k base) flag (end_ k base))

theorem residue (z:ℤ) (y:ℕ) (pos:0<y):
    (if PermissionDivisionSign.neg z then (y-z.natAbs%y)%y else z.natAbs%y)=(z:ZMod y).val:=by
  letI:NeZero y:=⟨Nat.ne_of_gt pos⟩
  by_cases negative:z<0
  · have mag:((z.natAbs:ℕ):ℤ)= -z:=by rw [Int.natCast_natAbs,abs_of_neg negative]
    have hx:(z:ZMod y)= -(z.natAbs:ZMod y):=by
      calc (z:ZMod y)=(-(-z):ℤ):=by rw [neg_neg]
           _= -((z.natAbs:ℕ):ZMod y):=by rw [←mag,Int.cast_neg,Int.cast_natCast]
    simp only [PermissionDivisionSign.neg,negative,decide_true,if_true,hx,ZMod.neg_val',ZMod.val_natCast]
  · have mag:((z.natAbs:ℕ):ℤ)=z:=by rw [Int.natCast_natAbs,abs_of_nonneg (by omega)]
    have hz:(z:ZMod y)=(z.natAbs:ZMod y):=by conv_lhs=>rw [←mag,Int.cast_natCast]
    simp only [PermissionDivisionSign.neg,negative,decide_false,Bool.false_eq_true,if_false,hz,ZMod.val_natCast]

theorem computed (k a b base:Term n) (v:Fin n→ℕ) (m:ℤ→Bool) (z:ℤ) (y:ℕ)
    (pos:0<y) (zw:z.natAbs<2^(k.eval v)) (yw:y<2^((W k).eval v))
    (af:a.eval v+(W k).eval v≤base.eval v) (bf:b.eval v+(W k).eval v≤base.eval v)
    (av:view m (a.eval v) ((W k).eval v)=encode ((W k).eval v) (z:Word ((W k).eval v)))
    (bv:view m (b.eval v) ((W k).eval v)=BitStream.low ((W k).eval v) y []):
    let t:=rows 0 m ((family k a b base).rows v)
    (∀i:ℕ,i<base.eval v → t i=m i) ∧ view t ((output k base).eval v) ((W k).eval v)=BitStream.low ((W k).eval v) (z:ZMod y).val []:=by
  let K:=k.eval v;let w:=K+1;let A:=a.eval v;let B:=b.eval v;let d:=base.eval v;let flag:=A+K
  let d1:=(first_ k base).eval v;let R:=(r k base).eval v;let d2:=(second k base).eval v
  let C:=(c k base).eval v;let d3:=(end_ k base).eval v
  let t:=rows 0 m ((PermissionGaussianNegate.emit (W k) a (a.plus k) base).rows v)
  let s:=rows 0 t ((PermissionDivisionPrinter.emitter (W k) (oT (W k) base) b (first_ k base)).rows v)
  let h:=rows 0 s ((PermissionEuclideanComplement.family (W k) (r k base) b (second k base)).rows v)
  have wt:(W k).eval v=w:=rfl
  have mag:(oT (W k) base).eval v=PermissionGaussianNegate.out w d:=by
    simp only [oT,PermissionGaussianNegate.mT,Term.plus,Term.times_value,Term.eval,Bin.eval,wt,
      PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch];rfl
  have d1fit:d≤d1:=by
    change _≤(oT (W k) base).eval v+w;rw [mag];unfold PermissionGaussianNegate.out PermissionGaussianNegate.mux PermissionGaussianNegate.scratch;omega
  have rs:d1≤R:=PermissionEuclideanSweep.later (W k) (first_ k base) v
  have cs:d2≤C:=PermissionEuclideanComplement.later (W k) (second k base) v
  have rr:d2=R+w:=rfl
  have cc:d3=C+w:=rfl
  have old (i:ℕ) (hi:i<d):t i=m i:=by
    dsimp only [t];rw [PermissionGaussianNegate.printed];exact PermissionGaussianNegate.before _ _ _ d m i hi
  have abs_:view t ((oT (W k) base).eval v) w=BitStream.low w z.natAbs []:=by
    dsimp only [t];rw [PermissionGaussianNegate.printed,mag]
    exact PermissionGaussianNegate.absolute K A d m z zw af av
  have go:=PermissionEuclideanSweep.computed (W k) (oT (W k) base) b (first_ k base) v t z.natAbs y pos
    (zw.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ K))) yw le_rfl (bf.trans d1fit) abs_
    ((below_view m t d B w old bf).trans bv)
  have rdata:view s R w=BitStream.low w (z.natAbs%y) []:=go.2
  have old2 (i:ℕ) (hi:i<d):s i=m i:=(go.1 i (hi.trans_le d1fit)).trans (old i hi)
  have tt:d≤d2:=d1fit.trans (rs.trans (Nat.le_add_right ..))
  have go2:=PermissionEuclideanComplement.computed (W k) (r k base) b (second k base) v s (z.natAbs%y) y pos
    (Nat.mod_lt _ pos).le yw le_rfl (bf.trans tt) rdata ((below_view m s d B w old2 bf).trans bv)
  have old3 (i:ℕ) (hi:i<d):h i=m i:=(go2.1 i (hi.trans_le tt)).trans (old2 i hi)
  have posdata:view h R w=BitStream.low w (z.natAbs%y) []:=(below_view s h d2 R w go2.1 le_rfl).trans rdata
  have negdata:view h C w=BitStream.low w ((y-z.natAbs%y)%y) []:=go2.2
  have seen:h flag=PermissionDivisionSign.neg z:=(old3 flag (by change A+w≤d at af;dsimp [w,flag] at *;omega)).trans
    (PermissionGaussianSignedWord.memory_sign K A m z zw av)
  have low:d≤d3:=tt.trans (cs.trans (Nat.le_add_right ..))
  have sel:=mux_value w C R flag d3 h le_rfl (by omega) (by change A+w≤d at af;dsimp [w,flag] at *;omega)
  rw [seen,negdata,posdata] at sel
  have data:view (rows 0 h (muxRows w C R flag d3)) (d3+2*w) w=BitStream.low w (z:ZMod y).val []:=by
    rw [sel,←residue z y pos];cases PermissionDivisionSign.neg z <;> rfl
  have dest:(output k base).eval v=d3+2*w:=by change d3+((Term.constant 2).times (W k)).eval v=_;rw [Term.times_value];rfl
  dsimp only;simp only [family,Family.rows,mux_template,rows_append,dest]
  exact ⟨fun i hi=>(mux_old w C R flag d3 h i (hi.trans_le low)).trans (old3 i hi),data⟩

#print axioms computed
end Paper7.PermissionEuclideanSigned
