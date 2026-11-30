import Paper7.NativeCauchyBinaryEndpoint
import Paper7.NativePublicGeometry

/-! Two actual binary source fields are the original physical row and
column slots. The fixed program derives the original signed-difference
endpoint itself and computes the entire original matrix coefficient. -/
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
namespace Paper7.NativeOriginalMatrix
open NativeBinary NativeCauchy NativePackets NativeCauchyMachine
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def prefixT (s:Term k):Term k:=(Term.constant 2).times (s.plus (.constant 1))
def liveT (w ell n s:Term k):Term k:=
  (shiftedResultT w ell n (prefixT s)).plus (NativeJetStore.sizeT w ell (n.plus (.constant 1)))
theorem live_value (w ell n s:Term k) (v:Fin k→ℕ):
    (liveT w ell n s).eval v=shiftedResult (w.eval v) (ell.eval v) (n.eval v) (2*(s.eval v+1))+
      NativeJetStore.size (w.eval v) (ell.eval v) (n.eval v+1):=by
  simp only [liveT,Term.plus,Term.eval,Bin.eval,shifted_result,prefixT,Term.times_value,NativeJetStore.sizeT]
  rfl

@[irreducible] def body:Family 8:=
  shiftedT (.var 0) (.var 1) (.var 2) (prefixT (.var 3)) ((Term.constant 2).times (.var 4))
    (.var 4) (.var 5) (((Term.var 4).plus (.var 7)).minus (.var 6))
@[irreducible] def column:Family 7:=
  NativeFieldChoice.code body (.var 3) (.var 4) ((Term.var 3).plus (.constant 1))
    (liveT (.var 0) (.var 1) (.var 2) (.var 3))
@[irreducible] def family:Family 6:=
  NativeFieldChoice.code column (.var 3) (.var 4) (.constant 0)
    (liveT (.var 0) (.var 1) (.var 2) (.var 3))

def fields (a row col:ℕ):List Bool:=
  (BitStream.low (a+1) row []).reverse++(BitStream.low (a+1) col []).reverse

theorem source_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B:ℕ} (G:Layout a B) (t:Word (a+1)) (p:Fin B)
    (i:Fin (G.rows p)) (j:Fin (G.cols p)) (z:AlgebraWord f w ell):
    let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (fields a (G.rowSlot p i).val (G.colSlot p j).val)
    rep f hm degree (rows 0 (NativeBinary.memory xs) (family.rows ![w,ell,n,a,2^a,t.val]))
      (shiftedResult w ell n (2*(a+1))) (weights G t z p i j):=by
  let row:ℕ:=(G.rowSlot p i).val
  let col:ℕ:=(G.colSlot p j).val
  let left_:=(BitStream.low (a+1) row []).reverse
  let right_:=(BitStream.low (a+1) col []).reverse
  let bs:=fields a row col
  let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree z)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
  let m:=NativeBinary.memory xs
  let v:Fin 6→ℕ:=![w,ell,n,a,2^a,t.val]
  let vrow:=extend v row
  let vboth:=extend vrow col
  have leftlen:left_.length=a+1:=by
    simp only [left_,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have rightlen:right_.length=a+1:=by
    simp only [right_,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have len:bs.length=2*(a+1):=by change (left_++right_).length=_;rw [List.length_append,leftlen,rightlen];omega
  have raw:view m 0 bs.length=bs:=
    (view_split m 0 bs (PermissionJetInverseSource.file ell (array f hm degree z)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)) (memory_view xs)).1
  have pair:=view_split m 0 left_ right_ raw
  have rowbits:view m 0 (a+1)=left_:=by simpa only [leftlen] using pair.1
  have colbits:view m (a+1) (a+1)=right_:=by simpa only [Nat.zero_add,leftlen,rightlen] using pair.2
  have power:((Term.constant 2).times (.var 4)).eval vboth=2^(a+1):=by
    rw [Term.times_value]
    change 2*2^a=2^(a+1)
    rw [pow_succ 2 a]
    omega
  have center:(Term.var 4).eval vboth=(origin a).val:=by
    change 2^a=(origin a).val
    exact (NativePublicGeometry.origin_value a).symm
  have endpoint:(((Term.var 4).plus (.var 7)).minus (.var 6)).eval vboth=(address G i j).val:=
    (NativePublicGeometry.address_value G i j).symm
  have original:=shifted_source_output (.var 0) (.var 1) (.var 2) (prefixT (.var 3))
    ((Term.constant 2).times (.var 4)) (.var 4) (.var 5) (((Term.var 4).plus (.var 7)).minus (.var 6))
    vboth f hm degree rfl (origin a) t (address G i j) power center rfl endpoint z bs
    (by rw [prefixT,Term.times_value];change 2*(a+1)=bs.length;exact len.symm)
  dsimp only at original
  rw [len] at original
  have originalBody:rep f hm degree (rows 0 m (body.rows vboth))
      (shiftedResult w ell n (2*(a+1))) (weights G t z p i j):=by
    rw [body]
    exact original
  have width:2^a≤2^(a+1):=Nat.pow_le_pow_right (by decide) (by omega)
  have byrow:=NativeFieldChoice.value column (.var 3) (.var 4) (.constant 0)
    (liveT (.var 0) (.var 1) (.var 2) (.var 3)) v row m width (G.rowSlot p i).isLt rowbits
  have bycol:=NativeFieldChoice.value body (.var 3) (.var 4) ((Term.var 3).plus (.constant 1))
    (liveT (.var 0) (.var 1) (.var 2) (.var 3)) vrow col m width (G.colSlot p j).isLt colbits
  have rowbound:=NativeFieldChoice.live_bound column (.var 4)
    (liveT (.var 0) (.var 1) (.var 2) (.var 3)) v
  have colbound:=NativeFieldChoice.live_bound body (.var 4)
    (liveT (.var 0) (.var 1) (.var 2) (.var 3)) vrow
  rw [live_value] at rowbound colbound
  change shiftedResult w ell n (2*(a+1))+NativeJetStore.size w ell (n+1)<_ at rowbound colbound
  dsimp only
  rw [family]
  intro q h hq hh
  apply Eq.trans ?_ (originalBody q h hq hh)
  apply view_congr
  intro b hb
  have span:=after w (shiftedResult w ell n (2*(a+1))) _ _
    (PermissionCoordinateGrid.address_lt _ _ _ _ hq hh)
  change shiftedResult w ell n (2*(a+1))+w*(q*(n+1)+h)+w≤
    shiftedResult w ell n (2*(a+1))+NativeJetStore.size w ell (n+1) at span
  have first:=byrow (slot w (shiftedResult w ell n (2*(a+1))) (n+1) q h+b) (by unfold slot;omega)
  have second:=bycol (slot w (shiftedResult w ell n (2*(a+1))) (n+1) q h+b) (by unfold slot;omega)
  conv at first =>
    rhs
    rw [column]
  exact first.trans second

#print axioms source_output
end Paper7.NativeOriginalMatrix
