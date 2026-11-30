import Paper7.NativeSourceModeLoop
import Paper7.NativeOwnerSymbols

/-! The complete public tile loop selects the source owner from the
two original symbols and visits every mode, including empty tiles. -/
namespace Paper7.NativeSourceProduct
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

def tileArgs:Fin 23→Term 25:=![.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 24,
  .var 10,.var 11,NativeOwnerAddress.ownerAt ((Term.var 10).plus (.constant 1)) (.var 12) (.var 9) (.var 24),
  .var 13,.var 14,.var 15,.var 16,(Term.var 17).plus (((Term.var 6).times (.var 5)).times (.var 24)),
  .var 18,.var 19,.var 20,.var 21,.var 22,.var 23]
def tileInner:Family 25:=Family.Window.place modeFamily tileArgs (.constant 0)
def tileFamily:Family 24:=.each (.var 8) tileInner

theorem tile_rows (v:Fin 24→ℕ) (t:ℕ):
    tileInner.rows (extend v t)=modeFamily.rows
      ![v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,t,v 10,v 11,
        v 12+(v 10+1)*(if v 9≤t then 1 else 0),v 13,v 14,v 15,v 16,v 17+v 6*v 5*t,
        v 18,v 19,v 20,v 21,v 22,v 23]:=by
  rw [tileInner,NativeFamilyCompose.zero_rows]
  congr 1
  funext i
  fin_cases i <;>
    simp only [Family.Window.args,tileArgs,Matrix.cons_val_zero',Matrix.cons_val_succ',
      NativeOwnerAddress.ownerAt,Term.plus,Term.times_value,Term.eval,Bin.eval,
      NativeOwnerAddress.bit_value,extend] <;> rfl

theorem tiles_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell h N K expLen s R half groupWidth group symbols indexAt tilesAt flagsAt coeffAt expAt
      masked acc filtered temp buffer base:ℕ)
    (m:ℤ→Bool) (index source:ℕ→ℕ) (bits:ℕ→Bool) (bs:ℕ→ℕ→List Bool) (low high:ℕ)
    (initial:AlgebraWord f w ell) (expLength:∀t,t<R → ∀k,k<K → (bs t k).length=expLen)
    (bounded:∀j,j<N → index j<2^h) (targets:R≤2^(s+1)) (tiles:∀j,j<N → source j<2^(s+1))
    (lowBound:low<2^(groupWidth+1)) (highBound:high<2^(groupWidth+1)) (groupBound:group<2^(groupWidth+1))
    (indexfit:indexAt+N*h≤masked) (tilefit:tilesAt+(s+1)*N≤masked) (flagsfit:flagsAt+N≤masked)
    (coefffit:coeffAt+(n+1)*w≤masked) (expfit:expAt+(expLen*K)*R≤masked)
    (ownerfit:symbols+2*(groupWidth+1)≤masked) (maskfit:masked+expLen≤acc)
    (accfit:acc+NativeJetStore.size w ell (n+1)≤filtered) (filterfit:filtered+N≤temp)
    (tempfit:temp+NativeJetStore.size w ell (n+1)≤buffer)
    (momentSpace:buffer+(N*h+N+(n+1)*w)≤base)
    (powerSpace:buffer+(expLen+NativeJetStore.size w ell (n+1)+w*(n+1))≤base)
    (productSpace:buffer+(NativeJetStore.size w ell (n+1)+NativeJetStore.size w ell (n+1)+w*(n+1))≤base)
    (indices:view m indexAt (N*h)=NativeMoment.indexFile h N index)
    (fields_:∀j,j<N → view m (tilesAt+(s+1)*j) (s+1)=(BitStream.low (s+1) (source j) []).reverse)
    (bits_:∀j,j<N → m (flagsAt+j:ℕ)=bits j)
    (coefficients:view m coeffAt ((n+1)*w)=NativeMoment.coefficientFile (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    (exponents:∀t,t<R → ∀k,k<K → view m (expAt+(expLen*K)*t+expLen*k) expLen=bs t k)
    (first:view m symbols (groupWidth+1)=(BitStream.low (groupWidth+1) low []).reverse)
    (last:view m (symbols+(groupWidth+1)) (groupWidth+1)=(BitStream.low (groupWidth+1) high []).reverse)
    (current:rep f hm degree m acc initial):
    let v:Fin 24→ℕ:=![w,ell,n,h,N,K,expLen,s,R,half,groupWidth,group,symbols,indexAt,tilesAt,flagsAt,
      coeffAt,expAt,masked,acc,filtered,temp,buffer,base]
    let out:=rows 0 m (tileFamily.rows v)
    (∀j:ℕ,j<masked → out j=m j) ∧
      rep f hm degree out acc (initial*∏t∈Finset.range R,∏k∈Finset.range K,
        if (if half≤t then high else low)=group then
          (NativeMoment.moment (AlgebraWord f w ell) N k index
            (fun j=>bits j && decide (source j=t)))^NativeJetBinaryPower.exponent (bs t k) else 1):=by
  let v:Fin 24→ℕ:=![w,ell,n,h,N,K,expLen,s,R,half,groupWidth,group,symbols,indexAt,tilesAt,flagsAt,
    coeffAt,expAt,masked,acc,filtered,temp,buffer,base]
  let body:=fun t=>tileInner.rows (extend v t)
  let factor:=fun t=>∏k∈Finset.range K,if (if half≤t then high else low)=group then
    (NativeMoment.moment (AlgebraWord f w ell) N k index
      (fun j=>bits j && decide (source j=t)))^NativeJetBinaryPower.exponent (bs t k) else 1
  have step:∀t,t<R → ∀(mem:ℤ→Bool) (y:AlgebraWord f w ell),
      (∀j:ℕ,j<masked → mem j=m j) → rep f hm degree mem acc y →
      (∀j:ℕ,j<masked → rows 0 mem (body t) j=mem j) ∧
        rep f hm degree (rows 0 mem (body t)) acc (y*factor t):=by
    intro t ht mem y saved live
    let owner:=if half≤t then high else low
    let ownerAt:=symbols+(groupWidth+1)*(if half≤t then 1 else 0)
    have ob:owner<2^(groupWidth+1):=by dsimp only [owner];split <;> assumption
    have ownerFits:ownerAt+(groupWidth+1)≤masked:=by
      dsimp only [ownerAt];split_ifs <;> omega
    have expbound:expAt+(expLen*K)*t+expLen*K≤masked:=by
      have le_:=Nat.mul_le_mul_left (expLen*K) (show t+1≤R by omega)
      rw [Nat.mul_add,Nat.mul_one] at le_
      omega
    have sourceView (a b:ℕ) (fit:a+b≤masked):view mem a b=view m a b:=by
      apply view_congr;intro j hj;exact saved _ (by omega)
    have indices_:=(sourceView _ _ indexfit).trans indices
    have fields:∀j,j<N → view mem (tilesAt+(s+1)*j) (s+1)=
        (BitStream.low (s+1) (source j) []).reverse:=by
      intro j hj
      have le_:=Nat.mul_le_mul_left (s+1) (show j+1≤N by omega)
      rw [Nat.mul_add,Nat.mul_one] at le_
      exact (sourceView _ _ (by omega)).trans (fields_ j hj)
    have flags:∀j,j<N → mem (flagsAt+j:ℕ)=bits j:=fun j hj=>(saved _ (by omega)).trans (bits_ j hj)
    have coeff_:=(sourceView _ _ coefffit).trans coefficients
    have exp_:∀k,k<K → view mem (expAt+(expLen*K)*t+expLen*k) expLen=bs t k:=by
      intro k hk
      have le_:=Nat.mul_le_mul_left expLen (show k+1≤K by omega)
      rw [Nat.mul_add,Nat.mul_one] at le_
      exact (sourceView _ _ (by omega)).trans (exponents t ht k hk)
    have owner_:view mem ownerAt (groupWidth+1)=(BitStream.low (groupWidth+1) owner []).reverse:=by
      rw [sourceView _ _ ownerFits]
      dsimp only [ownerAt,owner]
      split_ifs
      · simpa only [Nat.mul_one] using last
      · simpa only [Nat.mul_zero,Nat.add_zero] using first
    have ran:=modes_value f hm degree w ell h N K expLen s t groupWidth group ownerAt
      indexAt tilesAt flagsAt coeffAt (expAt+(expLen*K)*t) masked acc filtered temp buffer base
      mem index source bits (bs t) owner y (expLength t ht) bounded (by omega) tiles ob groupBound
      indexfit tilefit flagsfit coefffit expbound ownerFits maskfit accfit filterfit tempfit
      momentSpace powerSpace productSpace indices_ fields flags coeff_ exp_ owner_ live
    simpa only [body,tile_rows] using ran
  exact NativeJetFold.multiplicative_from f hm degree m m masked acc R body factor initial
    (fun _ _=>rfl) current step

#print axioms tiles_value
end Paper7.NativeSourceProduct
