import Paper7.NativeSourceProductStep
import Paper7.NativeOwnedExponent
import Paper7.NativeJetRangeFrame

/-! Every original conditional source factor is evaluated in one
memory: read actual owner, mask the exponent, filter original bits,
compute and power the moment, and multiply the live accumulator. -/
namespace Paper7.NativeSourceProduct
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial

@[irreducible] def owned (w ell n h N count expLen s tile groupWidth group ownerAt
    indexAt tilesAt flagsAt coeffAt expAt masked acc filtered temp buffer base:Term k):Family k:=
  .seq (NativeOwnedExponent.code groupWidth group ownerAt expLen expAt masked base)
    (stage w ell n h N count expLen s tile indexAt tilesAt flagsAt coeffAt masked acc filtered temp buffer base)

theorem owned_value (w ell n h N count expLen s tile groupWidth group ownerAt
    indexAt tilesAt flagsAt coeffAt expAt masked acc filtered temp buffer base:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    (m:ℤ→Bool) (index source:ℕ→ℕ) (bits:ℕ→Bool) (bs:List Bool) (owner:ℕ)
    (y:AlgebraWord f (w.eval v) (ell.eval v)) (expLength:expLen.eval v=bs.length)
    (bounded:∀j,j<N.eval v → index j<2^(h.eval v))
    (target:tile.eval v<2^(s.eval v+1)) (tiles:∀j,j<N.eval v → source j<2^(s.eval v+1))
    (ownerBound:owner<2^(groupWidth.eval v+1)) (groupBound:group.eval v<2^(groupWidth.eval v+1))
    (indexfit:indexAt.eval v+N.eval v*h.eval v≤masked.eval v)
    (tilefit:tilesAt.eval v+(s.eval v+1)*N.eval v≤masked.eval v)
    (flagsfit:flagsAt.eval v+N.eval v≤masked.eval v)
    (coefffit:coeffAt.eval v+(r+1)*w.eval v≤masked.eval v)
    (expfit:expAt.eval v+expLen.eval v≤masked.eval v)
    (ownerfit:ownerAt.eval v+(groupWidth.eval v+1)≤masked.eval v)
    (maskfit:masked.eval v+expLen.eval v≤acc.eval v)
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
    (ownerField:view m (ownerAt.eval v) (groupWidth.eval v+1)=
      (BitStream.low (groupWidth.eval v+1) owner []).reverse)
    (current:rep f hm degree m (acc.eval v) y):
    let out:=rows 0 m ((owned w ell n h N count expLen s tile groupWidth group ownerAt
      indexAt tilesAt flagsAt coeffAt expAt masked acc filtered temp buffer base).rows v)
    (∀j:ℕ,j<masked.eval v → out j=m j) ∧
      rep f hm degree out (acc.eval v)
        (y*(if owner=group.eval v then
          (NativeMoment.moment (AlgebraWord f (w.eval v) (ell.eval v)) (N.eval v) (count.eval v) index
            (fun j=>bits j && decide (source j=tile.eval v)))^NativeJetBinaryPower.exponent bs else 1)):=by
  let mid:=rows 0 m ((NativeOwnedExponent.code groupWidth group ownerAt expLen expAt masked base).rows v)
  let bs':=if owner=group.eval v then bs else List.replicate bs.length false
  have picked:=NativeOwnedExponent.value groupWidth group ownerAt expLen expAt masked base v m owner bs expLength
    ownerBound groupBound ownerfit expfit (by omega) ownerField exponent_
  have old:∀j:ℕ,j<masked.eval v → mid j=m j:=fun j hj=>picked.1 j (by omega) (Or.inl hj)
  have current_:rep f hm degree mid (acc.eval v) y:=NativeJetStore.range_frame f hm degree y
    (fun j lower upper=>picked.1 j (by omega) (Or.inr (by omega))) current
  have index_:view mid (indexAt.eval v) (N.eval v*h.eval v)=NativeMoment.indexFile (h.eval v) (N.eval v) index:=by
    apply Eq.trans ?_ indices
    apply view_congr;intro j hj;exact old _ (by omega)
  have fields:∀j,j<N.eval v → view mid (tilesAt.eval v+(s.eval v+1)*j) (s.eval v+1)=
      (BitStream.low (s.eval v+1) (source j) []).reverse:=by
    intro j hj
    have bound:=(Nat.mul_le_mul_left (s.eval v+1) (show j+1≤N.eval v by omega))
    rw [Nat.mul_add,Nat.mul_one] at bound
    apply Eq.trans ?_ (fields_ j hj)
    apply view_congr;intro b hb;exact old _ (by omega)
  have flags:∀j,j<N.eval v → mid (flagsAt.eval v+j:ℕ)=bits j:=
    fun j hj=>(old _ (by omega)).trans (bits_ j hj)
  have coeff_:view mid (coeffAt.eval v) ((r+1)*w.eval v)=
      NativeMoment.coefficientFile (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f):=by
    apply Eq.trans ?_ coefficients
    apply view_congr;intro j hj;exact old _ (by omega)
  have hlen:expLen.eval v=bs'.length:=by
    dsimp only [bs']
    split
    · exact expLength
    · simpa only [List.length_replicate] using expLength
  have ran:=stage_value w ell n h N count expLen s tile indexAt tilesAt flagsAt coeffAt masked
    acc filtered temp buffer base v f hm degree nd mid index source bits bs' y hlen bounded target tiles
    (by omega) (by omega) (by omega) (by omega) maskfit accfit filterfit tempfit momentSpace powerSpace productSpace
    index_ fields flags coeff_ picked.2 current_
  dsimp only at ran ⊢
  rw [owned]
  simp only [Family.rows,rows_append]
  refine ⟨fun j hj=>(ran.1 j (by omega)).trans (old j hj),?_⟩
  dsimp only [bs'] at ran
  rw [NativeOwnedExponent.masked_power] at ran
  exact ran.2

#print axioms owned_value
end Paper7.NativeSourceProduct
