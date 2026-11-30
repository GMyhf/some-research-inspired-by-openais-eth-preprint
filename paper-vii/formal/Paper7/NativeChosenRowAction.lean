import Paper7.NativeChosenRowConstant
import Paper7.NativeChosenRowMode

/-! Every original legal row choice has one binary code, and the
same physical program evaluates its exact original signed action. -/
namespace Paper7.NativeChosenRow
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def choiceCode {B groups d K:ℕ} {s:Symbols B groups} {p:Fin B} {g:Fin groups}:
    Option (Target s p g d K)→ℕ
  | none=>0 | some u=>NativePublicChoice.code K u.1.val.val u.2.val

theorem code_injective {B groups d K:ℕ} {s:Symbols B groups} {p:Fin B} {g:Fin groups}:
    Function.Injective (choiceCode (s:=s) (p:=p) (g:=g) (d:=d) (K:=K)):=by
  intro x y same
  cases x with
  | none=>cases y with
    | none=>rfl
    | some u=>simp only [choiceCode,NativePublicChoice.code] at same;omega
  | some u=>cases y with
    | none=>simp only [choiceCode,NativePublicChoice.code] at same;omega
    | some v=>
      have eq:=NativePublicChoice.injective K u.1.val.val v.1.val.val u.2.val v.2.val u.2.isLt v.2.isLt same
      have tiles:u.1=v.1:=Subtype.ext (Fin.ext eq.1)
      have modes:u.2=v.2:=Fin.ext eq.2
      exact congrArg some (Prod.ext tiles modes)

theorem action_value (w ell n a bound t N R K period choiceWidth choiceAt rowAt columnsAt dataAt flag buffer base dest:Term k)
    (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    {B d groups:ℕ} {G:Layout (a.eval v) B} (L:TileMap G d groups) (s:Symbols B groups) (printed:Printed L s)
    (small:d<a.eval v) (T:Word (a.eval v+1)) (active:Active d T)
    (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (pick:Option (Target s p g d (K.eval v)))
    (order:Fin (N.eval v)≃Cols L p g) (bits:Cols L p g→Bool)
    (z:AlgebraWord f (w.eval v) (ell.eval v)) (m:ℤ→Bool)
    (power:bound.eval v=2^(a.eval v)) (tv:t.eval v=T.val) (tiles:R.eval v=2^(d+1)) (period_:period.eval v=2^(d+1))
    (rowfit:rowAt.eval v+(a.eval v+1)≤buffer.eval v)
    (columnsfit:columnsAt.eval v+(NativeLocalRow.columnsLengthT a N).eval v≤buffer.eval v)
    (datafit:dataAt.eval v+(NativeOriginalMatrix.payloadT w ell n).eval v≤buffer.eval v)
    (localSpace:buffer.eval v+(NativeLocalRow.sourceLengthT w ell n a N).eval v≤base.eval v)
    (tileSpace:buffer.eval v+(NativeOriginalTile.sourceLengthT w ell n a).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤buffer.eval v)
    (flagfit:flag.eval v<dest.eval v)
    (choiceBound:(NativeBinaryChoice.limit R K).eval v≤2^(choiceWidth.eval v+1))
    (row:view m (rowAt.eval v) (a.eval v+1)=(BitStream.low (a.eval v+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse)
    (columns:view m (columnsAt.eval v) ((NativeLocalRow.columnsLengthT a N).eval v)=
      NativeMoment.indexFile (a.eval v+1) (N.eval v)
        (NativeMoment.natFile (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val))++
      NativeMoment.flagFile (N.eval v) (NativeMoment.boolFile (fun j=>bits (order j))))
    (data:view m (dataAt.eval v) ((NativeOriginalMatrix.payloadT w ell n).eval v)=
      PermissionJetInverseSource.file (ell.eval v) (array f hm degree z)
        (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f))
    (choice:view m (choiceAt.eval v) (choiceWidth.eval v+1)=
      (BitStream.low (choiceWidth.eval v+1) (choiceCode pick) []).reverse):
    let out:=rows 0 m ((family w ell n a bound t N R K period choiceWidth choiceAt rowAt columnsAt dataAt flag buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v)
        (ModeChoices.action (if m (flag.eval v) then localVal L s T z p g i bits else 1-localVal L s T z p g i bits)
          (fun u=>if m (flag.eval v) then targetCoeff L s small T z p g i u else -targetCoeff L s small T z p g i u) pick):=by
  cases pick with
  | none=>
    exact constant_value w ell n a bound t N R K period choiceWidth choiceAt rowAt columnsAt dataAt flag buffer base dest v
      f hm degree nd L s printed T p g i order bits z m power tv rowfit columnsfit datafit localSpace destfit flagfit
      choiceBound row columns data choice
  | some u=>
    have cross:=address_cross L s printed small T active p g i u.1.val u.1.property.1
    exact mode_value w ell n a bound t N R K period choiceWidth choiceAt rowAt columnsAt dataAt flag buffer base dest v
      f hm degree nd L small T p g i u.1.val u.2.val cross z m power tv period_
      (by rw [tiles];exact u.1.val.isLt) u.2.isLt rowfit datafit tileSpace destfit flagfit choiceBound row data choice

#print axioms code_injective
#print axioms action_value
end Paper7.NativeChosenRow
