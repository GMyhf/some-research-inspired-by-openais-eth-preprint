import Paper7.NativeFilteredMomentCall
import Paper7.NativeJetProductCall
import Paper7.NativeJetFold

/-! Accumulate a source-mode power in the same physical memory.
Each factor is computed from original assignment bits, binary tile
fields and an actual exponent field; stale scratch is cleared. -/
namespace Paper7.NativeSourceProduct
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial

@[irreducible] def stage (w ell n h N count expLen s tile indexAt tilesAt flagsAt coeffAt expAt
    acc filtered temp buffer base:Term k):Family k:=
  .seq (NativeFilteredMomentCall.call w ell n h N count expLen s tile indexAt tilesAt flagsAt
    coeffAt expAt filtered buffer base temp)
    (NativeJetProductCall.call w ell n acc temp coeffAt buffer base acc)

theorem stage_value (w ell n h N count expLen s tile indexAt tilesAt flagsAt coeffAt expAt
    acc filtered temp buffer base:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    (m:ℤ→Bool) (index source:ℕ→ℕ) (bits:ℕ→Bool) (bs:List Bool)
    (y:AlgebraWord f (w.eval v) (ell.eval v)) (expLength:expLen.eval v=bs.length)
    (bounded:∀j,j<N.eval v → index j<2^(h.eval v))
    (target:tile.eval v<2^(s.eval v+1)) (tiles:∀j,j<N.eval v → source j<2^(s.eval v+1))
    (indexfit:indexAt.eval v+N.eval v*h.eval v≤acc.eval v)
    (tilefit:tilesAt.eval v+(s.eval v+1)*N.eval v≤acc.eval v)
    (flagsfit:flagsAt.eval v+N.eval v≤acc.eval v)
    (coefffit:coeffAt.eval v+(r+1)*w.eval v≤acc.eval v)
    (expfit:expAt.eval v+expLen.eval v≤acc.eval v)
    (accfit:acc.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤filtered.eval v)
    (filterfit:filtered.eval v+N.eval v≤temp.eval v)
    (tempfit:temp.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (momentSpace:buffer.eval v+(NativeMomentCall.lengthT w n h N).eval v≤base.eval v)
    (powerSpace:buffer.eval v+(NativeJetPowerCall.lengthT w ell n expLen).eval v≤base.eval v)
    (productSpace:buffer.eval v+(NativeJetProductCall.lengthT w ell n).eval v≤base.eval v)
    (indices:view m (indexAt.eval v) (N.eval v*h.eval v)=NativeMoment.indexFile (h.eval v) (N.eval v) index)
    (fields_:∀j,j<N.eval v → view m (tilesAt.eval v+(s.eval v+1)*j) (s.eval v+1)=
      (BitStream.low (s.eval v+1) (source j) []).reverse)
    (bits_:∀j,j<N.eval v → m (flagsAt.eval v+j:ℕ)=bits j)
    (coefficients:view m (coeffAt.eval v) ((r+1)*w.eval v)=
      NativeMoment.coefficientFile (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f))
    (exponent_:view m (expAt.eval v) (expLen.eval v)=bs)
    (current:rep f hm degree m (acc.eval v) y):
    let out:=rows 0 m ((stage w ell n h N count expLen s tile indexAt tilesAt flagsAt coeffAt expAt
      acc filtered temp buffer base).rows v)
    (∀j:ℕ,j<acc.eval v → out j=m j) ∧
      rep f hm degree out (acc.eval v)
        (y*((NativeMoment.moment (AlgebraWord f (w.eval v) (ell.eval v)) (N.eval v) (count.eval v) index
          (fun j=>bits j && decide (source j=tile.eval v)))^NativeJetBinaryPower.exponent bs)):=by
  let mid:=rows 0 m ((NativeFilteredMomentCall.call w ell n h N count expLen s tile indexAt tilesAt flagsAt
    coeffAt expAt filtered buffer base temp).rows v)
  have factored:=NativeFilteredMomentCall.called w ell n h N count expLen s tile indexAt tilesAt flagsAt
    coeffAt expAt filtered buffer base temp v f hm degree nd m index source bits bs expLength bounded target tiles
    (by omega) (by omega) (by omega) (by omega) (by omega) filterfit tempfit momentSpace powerSpace
    indices fields_ bits_ coefficients exponent_
  have still:=PermissionJetRingRegisters.unchanged f hm degree y factored.1 accfit current
  have coeff_:view mid (coeffAt.eval v) (w.eval v*(r+1))=
      words (w.eval v) (r+1) (fun i=>if hi:i<r+1 then
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f) ⟨i,hi⟩ else 0):=by
    have old:view mid (coeffAt.eval v) ((r+1)*w.eval v)=view m (coeffAt.eval v) ((r+1)*w.eval v):=by
      apply view_congr;intro j hj;exact factored.1 _ (by omega)
    rw [Nat.mul_comm (w.eval v) (r+1),old,coefficients]
    rfl
  have multiplied:=NativeJetProductCall.called w ell n acc temp coeffAt buffer base acc v f hm degree nd mid y
    ((NativeMoment.moment (AlgebraWord f (w.eval v) (ell.eval v)) (N.eval v) (count.eval v) index
      (fun j=>bits j && decide (source j=tile.eval v)))^NativeJetBinaryPower.exponent bs)
    (by omega) tempfit (by rw [Nat.mul_comm (w.eval v) (r+1)];omega) productSpace
    (by omega) still factored.2 coeff_
  dsimp only
  rw [stage]
  simp only [Family.rows,rows_append]
  exact ⟨fun j hj=>(multiplied.1 j (by omega) (Or.inl hj)).trans (factored.1 j (by omega)),multiplied.2⟩

#print axioms stage_value
end Paper7.NativeSourceProduct
