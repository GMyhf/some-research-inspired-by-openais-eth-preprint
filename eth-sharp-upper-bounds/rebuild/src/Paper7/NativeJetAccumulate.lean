import Paper7.NativeJetProductCall
import Paper7.NativeJetRangeFrame
import Paper7.NativeMomentSource

/-! Compose any proved physical factor program with the actual
whole-ring product call, retaining its independent source prefix. -/
namespace Paper7.NativeJetAccumulate
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def code (F:Family k) (w ell n acc temp coeffAt buffer base:Term k):Family k:=
  .seq F (NativeJetProductCall.call w ell n acc temp coeffAt buffer base acc)

theorem value (F:Family k) (w ell n acc temp coeffAt buffer base:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    (m:ℤ→Bool) (x y:AlgebraWord f (w.eval v) (ell.eval v))
    (coefffit:coeffAt.eval v+(r+1)*w.eval v≤acc.eval v)
    (banks:acc.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤temp.eval v)
    (tempfit:temp.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (space:buffer.eval v+(NativeJetProductCall.lengthT w ell n).eval v≤base.eval v)
    (current:rep f hm degree m (acc.eval v) y)
    (coefficients:view m (coeffAt.eval v) ((r+1)*w.eval v)=
      NativeMoment.coefficientFile (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f))
    (factor:
      (∀j:ℕ,j<buffer.eval v →
        (j<temp.eval v ∨ temp.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) →
          rows 0 m (F.rows v) j=m j) ∧
        rep f hm degree (rows 0 m (F.rows v)) (temp.eval v) x):
    let out:=rows 0 m ((code F w ell n acc temp coeffAt buffer base).rows v)
    (∀j:ℕ,j<acc.eval v → out j=m j) ∧ rep f hm degree out (acc.eval v) (y*x):=by
  let mid:=rows 0 m (F.rows v)
  have preserved:=NativeJetStore.range_frame f hm degree y
    (fun j _ upper=>factor.1 j (by omega) (Or.inl (by omega))) current
  have coeff_:view mid (coeffAt.eval v) (w.eval v*(r+1))=
      PermissionCoordinateInput.words (w.eval v) (r+1) (fun i=>if hi:i<r+1 then
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) ⟨i,hi⟩ else 0):=by
    have kept:view mid (coeffAt.eval v) ((r+1)*w.eval v)=view m (coeffAt.eval v) ((r+1)*w.eval v):=by
      apply view_congr;intro j hj;exact factor.1 _ (by omega) (Or.inl (by omega))
    rw [Nat.mul_comm (w.eval v) (r+1),kept,coefficients]
    rfl
  have computed:=NativeJetProductCall.called w ell n acc temp coeffAt buffer base acc v f hm degree nd mid y x
    (by omega) tempfit (by rw [Nat.mul_comm (w.eval v) (r+1)];omega) space (by omega)
    preserved factor.2 coeff_
  dsimp only
  simp only [code,Family.rows,rows_append]
  exact ⟨fun j hj=>(computed.1 j (by omega) (Or.inl hj)).trans (factor.1 j (by omega) (Or.inl (by omega))),computed.2⟩

#print axioms value
end Paper7.NativeJetAccumulate
