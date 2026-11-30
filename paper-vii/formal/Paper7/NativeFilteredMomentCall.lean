import Paper7.NativeInputFilterLoop
import Paper7.NativeMomentPowerCall
import Paper7.NativeFamilyCompose

/-! Each source mode filters the actual original column bits by
actual binary tile fields, computes the full moment, and raises that
computed value to the actual binary exponent in the same memory. -/
namespace Paper7.NativeFilteredMomentCall
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def filterArgs (s tile N tilesAt flagsAt filtered cap:Term k):Fin 7→Term k:=
  ![s,tile,N,tilesAt,flagsAt,filtered,cap]
def filter (s tile N tilesAt flagsAt filtered cap:Term k):Family k:=
  Family.Window.place NativeInputFilter.family (filterArgs s tile N tilesAt flagsAt filtered cap) (.constant 0)
@[irreducible] def call (w ell n h N count expLen s tile indexAt tilesAt flagsAt coeffAt expAt filtered buffer base dest:Term k):Family k:=
  .seq (filter s tile N tilesAt flagsAt filtered base)
    (NativeMomentPowerCall.call w ell n h N count expLen indexAt filtered coeffAt expAt buffer base dest)

theorem filter_rows (s tile N tilesAt flagsAt filtered cap:Term k) (v:Fin k→ℕ):
    (filter s tile N tilesAt flagsAt filtered cap).rows v=NativeInputFilter.family.rows
      ![s.eval v,tile.eval v,N.eval v,tilesAt.eval v,flagsAt.eval v,filtered.eval v,cap.eval v]:=by
  rw [filter,NativeFamilyCompose.zero_rows]
  congr 1
  funext i;fin_cases i <;> rfl

theorem called (w ell n h N count expLen s tile indexAt tilesAt flagsAt coeffAt expAt filtered buffer base dest:Term k)
    (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    (m:ℤ→Bool) (index source:ℕ→ℕ) (bits:ℕ→Bool) (bs:List Bool) (expLength:expLen.eval v=bs.length)
    (bounded:∀j,j<N.eval v → index j<2^(h.eval v))
    (target:tile.eval v<2^(s.eval v+1)) (tiles:∀j,j<N.eval v → source j<2^(s.eval v+1))
    (indexfit:indexAt.eval v+N.eval v*h.eval v≤filtered.eval v)
    (tilefit:tilesAt.eval v+(s.eval v+1)*N.eval v≤filtered.eval v)
    (flagsfit:flagsAt.eval v+N.eval v≤filtered.eval v)
    (coefffit:coeffAt.eval v+(r+1)*w.eval v≤filtered.eval v)
    (expfit:expAt.eval v+expLen.eval v≤filtered.eval v)
    (filterfit:filtered.eval v+N.eval v≤dest.eval v)
    (bankfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (momentSpace:buffer.eval v+(NativeMomentCall.lengthT w n h N).eval v≤base.eval v)
    (powerSpace:buffer.eval v+(NativeJetPowerCall.lengthT w ell n expLen).eval v≤base.eval v)
    (indices:view m (indexAt.eval v) (N.eval v*h.eval v)=NativeMoment.indexFile (h.eval v) (N.eval v) index)
    (fields_:∀j,j<N.eval v → view m (tilesAt.eval v+(s.eval v+1)*j) (s.eval v+1)=
      (BitStream.low (s.eval v+1) (source j) []).reverse)
    (bits_:∀j,j<N.eval v → m (flagsAt.eval v+j:ℕ)=bits j)
    (coefficients:view m (coeffAt.eval v) ((r+1)*w.eval v)=
      NativeMoment.coefficientFile (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f))
    (exponent_:view m (expAt.eval v) (expLen.eval v)=bs):
    let out:=rows 0 m ((call w ell n h N count expLen s tile indexAt tilesAt flagsAt coeffAt expAt filtered buffer base dest).rows v)
    (∀j:ℕ,j<filtered.eval v → out j=m j) ∧
      rep f hm degree out (dest.eval v)
        ((NativeMoment.moment (AlgebraWord f (w.eval v) (ell.eval v)) (N.eval v) (count.eval v) index
          (fun j=>bits j && decide (source j=tile.eval v)))^NativeJetBinaryPower.exponent bs):=by
  let mid:=rows 0 m ((filter s tile N tilesAt flagsAt filtered base).rows v)
  have filtered_:=NativeInputFilter.value (s.eval v) (tile.eval v) (N.eval v) (tilesAt.eval v) (flagsAt.eval v)
    (filtered.eval v) (base.eval v) m source bits target tiles tilefit flagsfit (by omega) fields_ bits_
  have old:∀j:ℕ,j<filtered.eval v → mid j=m j:=by
    simpa only [mid,filter_rows] using filtered_.1
  have flags:view mid (filtered.eval v) (N.eval v)=
      NativeMoment.flagFile (N.eval v) (fun j=>bits j && decide (source j=tile.eval v)):=by
    simpa only [mid,filter_rows] using filtered_.2
  have indices_:view mid (indexAt.eval v) (N.eval v*h.eval v)=NativeMoment.indexFile (h.eval v) (N.eval v) index:=by
    apply Eq.trans ?_ indices
    apply view_congr;intro j hj;exact old _ (by omega)
  have coeff_:view mid (coeffAt.eval v) ((r+1)*w.eval v)=
      NativeMoment.coefficientFile (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f):=by
    apply Eq.trans ?_ coefficients
    apply view_congr;intro j hj;exact old _ (by omega)
  have exp_:view mid (expAt.eval v) (expLen.eval v)=bs:=by
    apply Eq.trans ?_ exponent_
    apply view_congr;intro j hj;exact old _ (by omega)
  have ran:=NativeMomentPowerCall.called w ell n h N count expLen indexAt filtered coeffAt expAt buffer base dest v
    f hm degree nd mid index (fun j=>bits j && decide (source j=tile.eval v)) bs expLength bounded
    (by omega) filterfit (by omega) (by omega) bankfit momentSpace powerSpace indices_ flags coeff_ exp_
  dsimp only
  rw [call]
  simp only [Family.rows,rows_append]
  exact ⟨fun j hj=>(ran.1 j (by omega)).trans (old j hj),ran.2⟩

#print axioms called
end Paper7.NativeFilteredMomentCall
