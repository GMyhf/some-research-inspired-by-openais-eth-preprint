import Paper7.NativeSourceProductPrepared

/-! One finite-source program computes the entire source product,
starting with actual physical column fields and unfiltered original
bits. Every loop and multiplication runs in the same ordinary memory. -/
namespace Paper7.NativeSourceProduct
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

theorem source_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell a d N K H R half groupWidth group G:ℕ) (col index tile:ℕ→ℕ) (bits:ℕ→Bool)
    (low high:ℕ) (ex:ℕ→ℕ→ℕ→ℕ) (small:d<a)
    (tileBound:∀j,j<N → tile j<2^(d+1)) (indexBound:∀j,j<N → index j<2^(a-d))
    (physical:∀j,j<N → col j=tile j+2^(d+1)*index j) (targets:R≤2^(d+1))
    (lowBound:low<2^(groupWidth+1)) (highBound:high<2^(groupWidth+1)) (groupBound:group<2^(groupWidth+1)):
    let v:Fin 13→ℕ:=![w,ell,n,a,d,N,K,H,R,half,groupWidth,group,G]
    let xs:=sourceFile a N groupWidth H K R G col bits low high ex
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
    rep f hm degree (rows 0 (NativeBinary.memory xs) (machineFamily.rows v)) (accumulator v)
      (∏g∈Finset.range G,∏t∈Finset.range R,∏k∈Finset.range K,
        if (if half≤t then high else low)=group then
          (NativeMoment.moment (AlgebraWord f w ell) N k index
            (fun j=>bits j && decide (tile j=t)))^(ex g t k%2^H) else 1):=by
  let v:Fin 13→ℕ:=![w,ell,n,a,d,N,K,H,R,half,groupWidth,group,G]
  let xs:=sourceFile a N groupWidth H K R G col bits low high ex
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  let m:=NativeBinary.memory xs
  let mid:=rows 0 m (initialRows v)
  let bs:=fun g t k=>(BitStream.low H (ex g t k) []).reverse
  have input:=raw a N groupWidth H K R G col bits low high ex (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have init:=prepared f hm degree w ell a d N K H R half groupWidth group G col index tile bits
    low high ex small tileBound indexBound physical
  have baseFits:inputEnd v≤maskedBase v:=by unfold maskedBase tileBase;omega
  have sourceView (a' b':ℕ) (fit:a'+b' ≤ inputEnd v):view mid a' b'=view m a' b':=by
    apply view_congr;intro j hj
    exact init.1 _ (by change a'+j < inputEnd v;omega)
  have flagsfit:flagsAt a N+N ≤ inputEnd v:=by
    change flagsAt a N+N≤sourceEnd w n a N groupWidth H K R G
    unfold sourceEnd coefficientsAt exponentsAt symbolsAt
    omega
  have coefffit:coefficientsAt a N groupWidth H K R G+(n+1)*w ≤ inputEnd v:=le_rfl
  have expfit:exponentsAt a N groupWidth+H*K*R*G ≤ inputEnd v:=by
    change coefficientsAt a N groupWidth H K R G≤coefficientsAt a N groupWidth H K R G+(n+1)*w
    omega
  have symbolfit:symbolsAt a N+2*(groupWidth+1) ≤ inputEnd v:=by
    change exponentsAt a N groupWidth≤sourceEnd w n a N groupWidth H K R G
    unfold sourceEnd coefficientsAt
    omega
  have fields:∀j,j<N → view mid (tileBase v+(d+1)*j) (d+1)=
      (BitStream.low (d+1) (tile j) []).reverse:=by
    intro j hj
    have rawTile:view mid (tileBase v) (NativeMoment.indexFile (d+1) N tile).length=
        NativeMoment.indexFile (d+1) N tile:=by
      rw [NativeMoment.index_length]
      exact init.2.2.1
    exact NativeMoment.blocks_field (d+1) N (tileBase v) j
      (fun j=>(BitStream.low (d+1) (tile j) []).reverse)
      (fun _=>by simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]) mid hj rawTile
  have flags:∀j,j<N → mid (flagsAt a N+j:ℕ)=bits j:=by
    intro j hj
    exact (init.1 _ (by change flagsAt a N+j < inputEnd v;omega)).trans (input.2.2.1 j hj)
  have coeff_:=(sourceView _ _ coefffit).trans input.2.2.2.2.2.2
  have exponents:∀g,g<G → ∀t,t<R → ∀k,k<K →
      view mid (exponentsAt a N groupWidth+(H*K*R)*g+(H*K)*t+H*k) H=bs g t k:=by
    intro g hg t ht k hk
    have leG:=Nat.mul_le_mul_left (H*K*R) (show g+1≤G by omega)
    have leT:=Nat.mul_le_mul_left (H*K) (show t+1≤R by omega)
    have leK:=Nat.mul_le_mul_left H (show k+1≤K by omega)
    rw [Nat.mul_add,Nat.mul_one] at leG leT leK
    exact (sourceView _ _ (by omega)).trans (input.2.2.2.2.2.1 g hg t ht k hk)
  have first:=(sourceView _ _ (by omega : symbolsAt a N+(groupWidth+1) ≤ inputEnd v)).trans input.2.2.2.1
  have last:=(sourceView _ _ (by omega : symbolsAt a N+(groupWidth+1)+(groupWidth+1) ≤ inputEnd v)).trans input.2.2.2.2.1
  have bounded:∀j,j<N → index j<2^(a+1):=by
    intro j hj
    exact (indexBound j hj).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have computed:=groups_value f hm degree w ell (a+1) N K H d R half groupWidth group
    (symbolsAt a N) (inputEnd v) (tileBase v) (flagsAt a N)
    (coefficientsAt a N groupWidth H K R G) (exponentsAt a N groupWidth)
    (maskedBase v) (accumulator v) (filteredBase v) (temporary v) (bufferBase v) (workBase v) G
    mid index tile bits bs low high 1
    (by intros;simp only [bs,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero])
    bounded targets tileBound lowBound highBound groupBound
    (by change inputEnd v+N*(a+1) ≤ inputEnd v+N*(a+1)+N*(d+1);omega)
    (by change tileBase v+(d+1)*N≤tileBase v+N*(d+1);rw [Nat.mul_comm (d+1) N])
    (flagsfit.trans baseFits) (coefffit.trans baseFits) (expfit.trans baseFits) (symbolfit.trans baseFits)
    (by change maskedBase v+H≤maskedBase v+H+w;omega) le_rfl le_rfl le_rfl
    (by change bufferBase v+(N*(a+1)+N+(n+1)*w)≤
      bufferBase v+(N*(a+1)+N+(n+1)*w)+(H+registerSize v+w*(n+1))+(registerSize v+registerSize v+w*(n+1));omega)
    (by change bufferBase v+(H+registerSize v+w*(n+1))≤
      bufferBase v+(N*(a+1)+N+(n+1)*w)+(H+registerSize v+w*(n+1))+(registerSize v+registerSize v+w*(n+1));omega)
    (by change bufferBase v+(registerSize v+registerSize v+w*(n+1))≤
      bufferBase v+(N*(a+1)+N+(n+1)*w)+(H+registerSize v+w*(n+1))+(registerSize v+registerSize v+w*(n+1));omega)
    init.2.1 fields flags coeff_ exponents first last init.2.2.2
  have output:=computed.2
  simp only [bs,NativeJetBinaryPower.padded_value,one_mul] at output
  dsimp only
  rw [program_split,rows_append,arguments]
  exact output

#print axioms source_output
end Paper7.NativeSourceProduct
