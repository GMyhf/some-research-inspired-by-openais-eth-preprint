import Paper7.NativeOwnedSourceProduct
import Paper7.NativeJetFoldFrom

/-! Visit every mode of one original tile, preserving one live
accumulator and the unchanged original finite source. -/
namespace Paper7.NativeSourceProduct
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

def modeExp:Term 24:=(Term.var 16).plus ((Term.var 6).times (.var 23))
def modeInner:Family 24:=owned (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 23) (.var 6)
  (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15)
  modeExp (.var 17) (.var 18) (.var 19) (.var 20) (.var 21) (.var 22)
def modeFamily:Family 23:=.each (.var 5) modeInner

theorem modes_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell h N K expLen s tile groupWidth group ownerAt indexAt tilesAt flagsAt coeffAt expAt
      masked acc filtered temp buffer base:ℕ)
    (m:ℤ→Bool) (index source:ℕ→ℕ) (bits:ℕ→Bool) (bs:ℕ→List Bool) (owner:ℕ)
    (initial:AlgebraWord f w ell) (expLength:∀j,j<K → (bs j).length=expLen)
    (bounded:∀j,j<N → index j<2^h) (target:tile<2^(s+1)) (tiles:∀j,j<N → source j<2^(s+1))
    (ownerBound:owner<2^(groupWidth+1)) (groupBound:group<2^(groupWidth+1))
    (indexfit:indexAt+N*h≤masked) (tilefit:tilesAt+(s+1)*N≤masked) (flagsfit:flagsAt+N≤masked)
    (coefffit:coeffAt+(n+1)*w≤masked) (expfit:expAt+expLen*K≤masked)
    (ownerfit:ownerAt+(groupWidth+1)≤masked) (maskfit:masked+expLen≤acc)
    (accfit:acc+NativeJetStore.size w ell (n+1)≤filtered) (filterfit:filtered+N≤temp)
    (tempfit:temp+NativeJetStore.size w ell (n+1)≤buffer)
    (momentSpace:buffer+(N*h+N+(n+1)*w)≤base)
    (powerSpace:buffer+(expLen+NativeJetStore.size w ell (n+1)+w*(n+1))≤base)
    (productSpace:buffer+(NativeJetStore.size w ell (n+1)+NativeJetStore.size w ell (n+1)+w*(n+1))≤base)
    (indices:view m indexAt (N*h)=NativeMoment.indexFile h N index)
    (fields_:∀j,j<N → view m (tilesAt+(s+1)*j) (s+1)=(BitStream.low (s+1) (source j) []).reverse)
    (bits_:∀j,j<N → m (flagsAt+j:ℕ)=bits j)
    (coefficients:view m coeffAt ((n+1)*w)=NativeMoment.coefficientFile (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    (exponents:∀j,j<K → view m (expAt+expLen*j) expLen=bs j)
    (ownerField:view m ownerAt (groupWidth+1)=(BitStream.low (groupWidth+1) owner []).reverse)
    (current:rep f hm degree m acc initial):
    let v:Fin 23→ℕ:=![w,ell,n,h,N,K,expLen,s,tile,groupWidth,group,ownerAt,indexAt,tilesAt,flagsAt,
      coeffAt,expAt,masked,acc,filtered,temp,buffer,base]
    let out:=rows 0 m (modeFamily.rows v)
    (∀j:ℕ,j<masked → out j=m j) ∧
      rep f hm degree out acc (initial*∏k∈Finset.range K,if owner=group then
        (NativeMoment.moment (AlgebraWord f w ell) N k index
          (fun j=>bits j && decide (source j=tile)))^NativeJetBinaryPower.exponent (bs k) else 1):=by
  let v:Fin 23→ℕ:=![w,ell,n,h,N,K,expLen,s,tile,groupWidth,group,ownerAt,indexAt,tilesAt,flagsAt,
    coeffAt,expAt,masked,acc,filtered,temp,buffer,base]
  let body:=fun j=>modeInner.rows (extend v j)
  let factor:=fun k=>if owner=group then (NativeMoment.moment (AlgebraWord f w ell) N k index
    (fun j=>bits j && decide (source j=tile)))^NativeJetBinaryPower.exponent (bs k) else 1
  have step:∀k,k<K → ∀(mem:ℤ→Bool) (y:AlgebraWord f w ell),
      (∀j:ℕ,j<masked → mem j=m j) → rep f hm degree mem acc y →
      (∀j:ℕ,j<masked → rows 0 mem (body k) j=mem j) ∧
        rep f hm degree (rows 0 mem (body k)) acc (y*factor k):=by
    intro k hk mem y saved live
    have expbound:expAt+expLen*k+expLen≤masked:=by
      have le_:=Nat.mul_le_mul_left expLen (show k+1≤K by omega)
      rw [Nat.mul_add,Nat.mul_one] at le_
      omega
    have sourceView (a b:ℕ) (fit:a+b≤masked):view mem a b=view m a b:=by
      apply view_congr;intro j hj;exact saved _ (by omega)
    have indices_:= (sourceView _ _ indexfit).trans indices
    have fields:∀j,j<N → view mem (tilesAt+(s+1)*j) (s+1)=
        (BitStream.low (s+1) (source j) []).reverse:=by
      intro j hj
      have le_:=Nat.mul_le_mul_left (s+1) (show j+1≤N by omega)
      rw [Nat.mul_add,Nat.mul_one] at le_
      exact (sourceView _ _ (by omega)).trans (fields_ j hj)
    have flags:∀j,j<N → mem (flagsAt+j:ℕ)=bits j:=fun j hj=>(saved _ (by omega)).trans (bits_ j hj)
    have coeff_:=(sourceView _ _ coefffit).trans coefficients
    have exp_:=(sourceView _ _ expbound).trans (exponents k hk)
    have owner_:=(sourceView _ _ ownerfit).trans ownerField
    have staged:=owned_value (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 23) (.var 6)
      (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15)
      modeExp (.var 17) (.var 18) (.var 19) (.var 20) (.var 21) (.var 22) (extend v k)
      f hm degree rfl mem index source bits (bs k) owner y
    simp only [modeExp,Term.plus,Term.times_value,Term.eval,Bin.eval,
      NativeMomentCall.length_value,NativeJetPowerCall.length_value,NativeJetProductCall.length_value] at staged
    exact staged (expLength k hk).symm bounded target tiles ownerBound groupBound
      indexfit tilefit flagsfit coefffit expbound ownerfit maskfit accfit filterfit tempfit
      momentSpace powerSpace productSpace indices_ fields flags coeff_ exp_ owner_ live
  exact NativeJetFold.multiplicative_from f hm degree m m masked acc K body factor initial
    (fun _ _=>rfl) current step

#print axioms modes_value
end Paper7.NativeSourceProduct
