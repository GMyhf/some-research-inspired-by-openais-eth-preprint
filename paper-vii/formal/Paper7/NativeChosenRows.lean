import Paper7.NativeChosenRowAction
import Paper7.NativeJetAccumulate
import Paper7.NativeJetFoldFrom

set_option maxHeartbeats 2400000

/-! The original rows are visited in order. Each actual choice field
selects its complete signed factor and the same live accumulator is
multiplied by that factor; all original source bytes remain unchanged. -/
namespace Paper7.NativeChosenRows
open NativeBinary NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

def choiceT:Term 23:=(Term.var 12).plus (((Term.var 10).plus (.constant 1)).times (.var 22))
def rowT:Term 23:=(Term.var 13).plus (((Term.var 3).plus (.constant 1)).times (.var 22))
def flagT:Term 23:=(Term.var 16).plus (.var 22)
def factor:Family 23:=NativeChosenRow.family
  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
  (.var 10) choiceT rowT (.var 14) (.var 15) flagT (.var 20) (.var 21) (.var 19)
def body:Family 23:=NativeJetAccumulate.code factor (.var 0) (.var 1) (.var 2)
  (.var 18) (.var 19) (.var 17) (.var 20) (.var 21)
def family:Family 22:=.each (.var 11) body

theorem product_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T) (p:Fin B) (g:Fin groups)
    (order:Fin N≃Cols L p g) (bits:Cols L p g→Bool) (rowBits:Fin (L.rows p g)→Bool)
    (pick:Fin (L.rows p g)→Option (Target s p g d K)) (z:AlgebraWord f w ell)
    (choiceWidth choicesAt rowsAt columnsAt dataAt flagsAt coeffAt acc temp buffer base:ℕ)
    (m:ℤ→Bool) (initial:AlgebraWord f w ell)
    (choicefit:choicesAt+(choiceWidth+1)*L.rows p g≤acc)
    (rowsfit:rowsAt+(a+1)*L.rows p g≤acc)
    (columnsfit:columnsAt+(N*(a+1)+N)≤acc)
    (datafit:dataAt+w*(ell*(n+1)+(n+1))≤acc)
    (flagsfit:flagsAt+L.rows p g≤acc) (coefffit:coeffAt+(n+1)*w≤acc)
    (banks:acc+NativeJetStore.size w ell (n+1)≤temp)
    (tempfit:temp+NativeJetStore.size w ell (n+1)≤buffer)
    (localSpace:buffer+((a+1)+(N*(a+1)+N)+w*(ell*(n+1)+(n+1)))≤base)
    (tileSpace:buffer+((a+1)+w*(ell*(n+1)+(n+1)))≤base)
    (productSpace:buffer+(NativeJetStore.size w ell (n+1)+NativeJetStore.size w ell (n+1)+w*(n+1))≤base)
    (choiceBound:2^(d+1)*K+1≤2^(choiceWidth+1))
    (choices:∀i:Fin (L.rows p g),view m (choicesAt+(choiceWidth+1)*i.val) (choiceWidth+1)=
      (BitStream.low (choiceWidth+1) (NativeChosenRow.choiceCode (pick i)) []).reverse)
    (rowFields:∀i:Fin (L.rows p g),view m (rowsAt+(a+1)*i.val) (a+1)=
      (BitStream.low (a+1) (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val []).reverse)
    (columnFields:view m columnsAt (N*(a+1)+N)=
      NativeMoment.indexFile (a+1) N (NativeMoment.natFile (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val))++
      NativeMoment.flagFile N (NativeMoment.boolFile (fun j=>bits (order j))))
    (payload:view m dataAt (w*(ell*(n+1)+(n+1)))=
      PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    (flags:∀i:Fin (L.rows p g),m (flagsAt+i.val:ℕ)=rowBits i)
    (coefficients:view m coeffAt ((n+1)*w)=NativeMoment.coefficientFile (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    (current:rep f hm degree m acc initial):
    let v:Fin 22→ℕ:=![w,ell,n,a,2^a,T.val,N,2^(d+1),K,2^(d+1),choiceWidth,L.rows p g,
      choicesAt,rowsAt,columnsAt,dataAt,flagsAt,coeffAt,acc,temp,buffer,base]
    let out:=rows 0 m (family.rows v)
    (∀j:ℕ,j<acc → out j=m j) ∧ rep f hm degree out acc
      (initial*∏i:Fin (L.rows p g),ModeChoices.action
        (if rowBits i then localVal L s T z p g i bits else 1-localVal L s T z p g i bits)
        (fun u=>if rowBits i then targetCoeff L s small T z p g i u else -targetCoeff L s small T z p g i u) (pick i)):=by
  let v:Fin 22→ℕ:=![w,ell,n,a,2^a,T.val,N,2^(d+1),K,2^(d+1),choiceWidth,L.rows p g,
    choicesAt,rowsAt,columnsAt,dataAt,flagsAt,coeffAt,acc,temp,buffer,base]
  let action:=fun i:Fin (L.rows p g)=>ModeChoices.action
    (if rowBits i then localVal L s T z p g i bits else 1-localVal L s T z p g i bits)
    (fun u=>if rowBits i then targetCoeff L s small T z p g i u else -targetCoeff L s small T z p g i u) (pick i)
  let term:=fun j=>if hj:j<L.rows p g then action ⟨j,hj⟩ else 1
  have step:∀j,j<L.rows p g → ∀(mem:ℤ→Bool) (y:AlgebraWord f w ell),
      (∀q:ℕ,q<acc → mem q=m q) → rep f hm degree mem acc y →
      (∀q:ℕ,q<acc → rows 0 mem (body.rows (extend v j)) q=mem q) ∧
        rep f hm degree (rows 0 mem (body.rows (extend v j))) acc (y*term j):=by
    intro j hj mem y saved live
    let i:Fin (L.rows p g):=⟨j,hj⟩
    have rowEnd:rowsAt+(a+1)*j+(a+1)≤acc:=by
      have h:=Nat.mul_le_mul_left (a+1) (show j+1≤L.rows p g by omega)
      rw [Nat.mul_add,Nat.mul_one] at h;omega
    have choiceEnd:choicesAt+(choiceWidth+1)*j+(choiceWidth+1)≤acc:=by
      have h:=Nat.mul_le_mul_left (choiceWidth+1) (show j+1≤L.rows p g by omega)
      rw [Nat.mul_add,Nat.mul_one] at h;omega
    have sourceView (a' b':ℕ) (fit:a'+b'≤acc):view mem a' b'=view m a' b':=by
      apply view_congr;intro q hq;exact saved _ (by omega)
    have row_:= (sourceView _ _ rowEnd).trans (rowFields i)
    have choice_:=(sourceView _ _ choiceEnd).trans (choices i)
    have columns_:=(sourceView _ _ columnsfit).trans columnFields
    have data_:=(sourceView _ _ datafit).trans payload
    have coeff_:=(sourceView _ _ coefffit).trans coefficients
    have flag_:mem (flagsAt+j:ℕ)=rowBits i:=(saved _ (by omega)).trans (flags i)
    have factor_:=NativeChosenRow.action_value
      (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
      (.var 10) choiceT rowT (.var 14) (.var 15) flagT (.var 20) (.var 21) (.var 19) (extend v j)
      f hm degree rfl L s printed small T active p g i (pick i) order bits z mem
    simp only [rowT,choiceT,flagT,Term.plus,Term.times_value,Term.eval,Bin.eval,
      NativeLocalRow.columnsLengthT,NativeLocalRow.source_length,NativeOriginalTile.source_length,
      NativeOriginalTile.destination,NativeOriginalMatrix.payload_value,NativeBinaryChoice.limit] at factor_
    have factored:=factor_ rfl rfl rfl rfl
      (by change rowsAt+(a+1)*j+(a+1)≤buffer;omega)
      (by change columnsAt+(N*(a+1)+N)≤buffer;omega)
      (by change dataAt+w*(ell*(n+1)+(n+1))≤buffer;omega) localSpace tileSpace
      tempfit (by change flagsAt+j<temp;omega) choiceBound row_ columns_ data_ choice_
    have flag_expanded:mem (extend v j 16+extend v j 22:ℕ)=rowBits i:=flag_
    rw [flag_expanded] at factored
    have computed:=NativeJetAccumulate.value factor (.var 0) (.var 1) (.var 2) (.var 18) (.var 19)
      (.var 17) (.var 20) (.var 21) (extend v j) f hm degree rfl mem (action i) y
      coefffit banks tempfit (by simpa only [NativeJetProductCall.length_value] using productSpace)
      live coeff_ factored
    simpa only [body,term,dif_pos hj] using computed
  have computed:=NativeJetFold.multiplicative_from f hm degree m m acc acc (L.rows p g)
    (fun j=>body.rows (extend v j)) term initial (fun _ _=>rfl) current step
  have product_:(∏j∈Finset.range (L.rows p g),term j)=∏i:Fin (L.rows p g),action i:=by
    rw [←Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    exact dif_pos i.isLt
  rw [product_] at computed
  exact computed

#print axioms product_value
end Paper7.NativeChosenRows
