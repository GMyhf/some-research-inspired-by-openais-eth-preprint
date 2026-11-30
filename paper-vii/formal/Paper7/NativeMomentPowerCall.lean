import Paper7.NativeMomentCall
import Paper7.NativeJetPowerCall

/-! A source factor is computed in one actual memory: first read all
original columns and form the moment, then read its original binary
exponent and power that very computed register. -/
namespace Paper7.NativeMomentPowerCall
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial

@[irreducible] def call (w ell n h N count expLen indexAt flagsAt coeffAt expAt buffer base dest:Term k):Family k:=
  .seq (NativeMomentCall.call w ell n h N count indexAt flagsAt coeffAt buffer base dest)
    (NativeJetPowerCall.call w ell n expLen expAt dest coeffAt buffer base dest)

theorem called (w ell n h N count expLen indexAt flagsAt coeffAt expAt buffer base dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    (m:ℤ→Bool) (index:ℕ→ℕ) (bits:ℕ→Bool) (bs:List Bool) (expLength:expLen.eval v=bs.length)
    (bounded:∀j,j<N.eval v → index j<2^(h.eval v))
    (indexfit:indexAt.eval v+N.eval v*h.eval v≤dest.eval v)
    (flagsfit:flagsAt.eval v+N.eval v≤dest.eval v)
    (coefffit:coeffAt.eval v+(r+1)*w.eval v≤dest.eval v)
    (expfit:expAt.eval v+expLen.eval v≤dest.eval v)
    (bankfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (momentSpace:buffer.eval v+(NativeMomentCall.lengthT w n h N).eval v≤base.eval v)
    (powerSpace:buffer.eval v+(NativeJetPowerCall.lengthT w ell n expLen).eval v≤base.eval v)
    (indices:view m (indexAt.eval v) (N.eval v*h.eval v)=NativeMoment.indexFile (h.eval v) (N.eval v) index)
    (flags:view m (flagsAt.eval v) (N.eval v)=NativeMoment.flagFile (N.eval v) bits)
    (coefficients:view m (coeffAt.eval v) ((r+1)*w.eval v)=
      NativeMoment.coefficientFile (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f))
    (exponent_:view m (expAt.eval v) (expLen.eval v)=bs):
    let out:=rows 0 m ((call w ell n h N count expLen indexAt flagsAt coeffAt expAt buffer base dest).rows v)
    (∀j:ℕ,j<dest.eval v → out j=m j) ∧
      rep f hm degree out (dest.eval v)
        ((NativeMoment.moment (AlgebraWord f (w.eval v) (ell.eval v)) (N.eval v) (count.eval v) index bits)^
          NativeJetBinaryPower.exponent bs):=by
  let mid:=rows 0 m ((NativeMomentCall.call w ell n h N count indexAt flagsAt coeffAt buffer base dest).rows v)
  have moment:=NativeMomentCall.called w ell n h N count indexAt flagsAt coeffAt buffer base dest v
    f hm degree nd m index bits bounded (by omega) (by omega) (by omega) momentSpace (by omega)
    indices flags coefficients
  have old (j:ℕ) (hj:j<dest.eval v):mid j=m j:=moment.1 j (by omega) (Or.inl hj)
  have exp_:view mid (expAt.eval v) (expLen.eval v)=bs:=by
    apply Eq.trans ?_ exponent_
    apply view_congr
    intro j hj
    exact old _ (by omega)
  have coeff_:view mid (coeffAt.eval v) (w.eval v*(r+1))=
      words (w.eval v) (r+1) (fun i=>if hi:i<r+1 then
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) ⟨i,hi⟩ else 0):=by
    rw [Nat.mul_comm (w.eval v) (r+1)]
    apply Eq.trans ?_ coefficients
    apply view_congr
    intro j hj
    exact old _ (by omega)
  have powered:=NativeJetPowerCall.called w ell n expLen expAt dest coeffAt buffer base dest v
    f hm degree nd mid
    (NativeMoment.moment (AlgebraWord f (w.eval v) (ell.eval v)) (N.eval v) (count.eval v) index bits)
    bs expLength (by omega) bankfit (by rw [Nat.mul_comm (w.eval v) (r+1)];omega)
    powerSpace (by omega) exp_ moment.2 coeff_
  dsimp only
  rw [call]
  simp only [Family.rows,rows_append]
  exact ⟨fun j hj=>(powered.1 j (by omega) (Or.inl hj)).trans (old j hj),powered.2⟩

#print axioms called
end Paper7.NativeMomentPowerCall
