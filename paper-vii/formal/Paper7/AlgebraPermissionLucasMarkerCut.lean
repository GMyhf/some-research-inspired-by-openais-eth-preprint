import Paper7.AlgebraPermissionLucasMarker
import Paper7.AlgebraPermissionExposedSolverAddress

/-! From the marked signed word compute the Lucas marker on the same
memory and remove it by real signed restoring division before any
modular reduction. -/
namespace Paper7.PermissionLucasMarkerCut
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def width (q:Term n):=q.plus (.constant 1)
def src (q base d:Term n):=PermissionLucasMarker.address_ (width q) base d
def tmp (q base d:Term n):=(src q base d).plus (width q)
def dst (q base d:Term n):=PermissionGaussianWordDivide.resT q (tmp q base d)
def family (q a base d:Term n):Family n:=.seq (PermissionLucasMarker.program (width q) base d)
  (PermissionGaussianWordDivide.emit q a (src q base d) (tmp q base d))

theorem computed (q a base d:Term n) (v:Fin n→ℕ) (m:ℤ→Bool) (y:ℤ)
    (positive:0<d.eval v) (height:6*d.eval v+1<q.eval v)
    (small:(y*PermissionLucasMarker.value (d.eval v)).natAbs<2^(q.eval v)) (fit:a.eval v+(width q).eval v≤base.eval v)
    (raw:view m (a.eval v) ((width q).eval v)=encode ((width q).eval v) ((y*PermissionLucasMarker.value (d.eval v):ℤ):Word ((width q).eval v))):
    let t:=rows 0 m ((family q a base d).rows v)
    (∀i:ℕ,i<base.eval v →t i=m i) ∧
      view t ((dst q base d).eval v) ((width q).eval v)=encode ((width q).eval v) (y:Word ((width q).eval v)):=by
  let W:=(width q).eval v;let b:=base.eval v;let S:=(src q base d).eval v
  let T:=(tmp q base d).eval v;let f:=PermissionLucasMarker.value (d.eval v)
  let t:=rows 0 m ((PermissionLucasMarker.program (width q) base d).rows v)
  obtain ⟨saved,marker⟩:=PermissionLucasMarker.computed (width q) base d v m
  have order:b≤S:=(PermissionLucasProduct.ordered (width q) base d (.constant 0) v).1
  have after:S+W=T:=rfl
  have fbound:f.natAbs<2^(q.eval v):=(PermissionLucasMarker.bound _).trans_lt (Nat.pow_lt_pow_right (by decide) height)
  have nz:=PermissionLucasMarker.nonzero_ _ positive
  have input:view t (a.eval v) W=encode W ((y*f:ℤ):Word W):=(below_view m t b _ W saved fit).trans raw
  obtain ⟨keep,result⟩:=PermissionGaussianWordDivide.value (q.eval v) (a.eval v) S T (y*f) f t nz (dvd_mul_left ..)
    small fbound (by change a.eval v+W≤T;omega) le_rfl input marker
  rw [Int.mul_ediv_cancel _ nz] at result
  dsimp only;rw [family,Family.rows,rows_append,PermissionGaussianWordDivide.printed,dst,PermissionExposedSolverAddress.div_address]
  exact ⟨fun i hi=>(keep i (by omega)).trans (saved i hi),result⟩

#print axioms computed
end Paper7.PermissionLucasMarkerCut
