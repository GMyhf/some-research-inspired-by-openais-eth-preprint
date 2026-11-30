import Paper7.AlgebraPermissionRightMarkerWord
import Paper7.AlgebraPermissionExposedSolverAddress

/-! The original marked soft word, the internally generated marker, and
the positive Pascal modulus occupy disjoint ranges of the same RAM. -/
namespace Paper7.PermissionRightMarkedCut
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def width (q:Term n):=q.plus (.constant 1)
def divisor (q L base:Term n):=PermissionRightMarkerWord.output q L base
def start (q L base:Term n):=PermissionRightMarkerWord.finish_ q L base
def quotient (q L base:Term n):=PermissionGaussianWordDivide.resT q (start q L base)
def modulus (q L base:Term n):=PermissionRightModulus.output q L base
def program (q a L base:Term n):Family n:=.seq (PermissionRightMarkerWord.family q L base)
  (PermissionGaussianWordDivide.emit q a (divisor q L base) (start q L base))

theorem later (q L base:Term n) (v:Fin n→ℕ):
    (modulus q L base).eval v+(width q).eval v≤(quotient q L base).eval v:=by
  obtain ⟨_,h,j⟩:=PermissionRightMarkerWord.layout q L base v
  change _≤(PermissionGaussianWordDivide.resT _ _).eval v
  rw [PermissionExposedSolverAddress.div_address]
  let t:=(start q L base).eval v
  have f:t≤PermissionGaussianWordDivide.result (q.eval v) t:=by
    unfold PermissionGaussianWordDivide.result PermissionGaussianDivideCore.out PermissionGaussianDivideCore.flag
      PermissionGaussianNegate.end_ PermissionGaussianNegate.out PermissionGaussianNegate.mux PermissionGaussianNegate.scratch
      PermissionDivisionSweep.base PermissionDivisionPhase.stride
    omega
  exact (h.trans ((Nat.le_add_right ..).trans j)).trans f

theorem computed (q a L base:Term n) (v:Fin n→ℕ) (m:ℤ→Bool) (i:ℕ) (y:ℤ)
    (mesh:L.eval v=2^i) (height:8*2^i+1<q.eval v)
    (small:(y*PermissionRightMarkerFactor.marker i).natAbs<2^(q.eval v))
    (fit:a.eval v+(width q).eval v≤base.eval v)
    (raw:view m (a.eval v) ((width q).eval v)=encode ((width q).eval v) ((y*PermissionRightMarkerFactor.marker i:ℤ):Word ((width q).eval v))):
    let w:=(width q).eval v;let t:=rows 0 m ((program q a L base).rows v)
    view t ((modulus q L base).eval v) w=encode w ((PermissionUniversalDecode.modulus i:ℕ):Word w) ∧
    view t ((quotient q L base).eval v) w=encode w (y:Word w):=by
  let W:=(width q).eval v;let b:=base.eval v;let S:=(divisor q L base).eval v
  let T:=(start q L base).eval v;let o:=(modulus q L base).eval v;let f:=PermissionRightMarkerFactor.marker i
  let t:=rows 0 m ((PermissionRightMarkerWord.family q L base).rows v)
  obtain ⟨saved,pascal,marker⟩:=PermissionRightMarkerWord.value q L base v m i mesh
  obtain ⟨o1,o2,o3⟩:=PermissionRightMarkerWord.layout q L base v
  change b≤o at o1;change o+W≤S at o2;change S+W≤T at o3
  have bound:f.natAbs<2^(q.eval v):=(PermissionRightMarkerFactor.bounds i).trans_lt (Nat.pow_lt_pow_right (by decide) height)
  have nz:=PermissionRightMarkerFactor.nonzero_ i
  have input:view t (a.eval v) W=encode W ((y*f:ℤ):Word W):=(below_view m t b _ W saved fit).trans raw
  have af:a.eval v+W≤b:=fit
  obtain ⟨keep,result⟩:=PermissionGaussianWordDivide.value (q.eval v) (a.eval v) S T (y*f) f t nz (dvd_mul_left ..)
    small bound (by change a.eval v+W≤T;omega) o3 input marker
  rw [Int.mul_ediv_cancel _ nz] at result
  dsimp only;rw [program,Family.rows,rows_append,PermissionGaussianWordDivide.printed,quotient,PermissionExposedSolverAddress.div_address]
  exact ⟨(below_view t _ T o W keep (by omega)).trans pascal,result⟩

#print axioms computed
end Paper7.PermissionRightMarkedCut
