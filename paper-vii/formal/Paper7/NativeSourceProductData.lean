import Paper7.NativeSourceExponentFile

/-! The source-powers file contains actual physical columns, original
assignment bits, the two original symbols, the binary exponent address,
and original monic coefficients. No moment or factor value is supplied. -/
namespace Paper7.NativeSourceProduct
open NativeBinary NativeMoment FinitePrecision PermissionCoordinateInput

def flagsAt (a N:ℕ):ℕ:=N*(a+1)
def symbolsAt (a N:ℕ):ℕ:=flagsAt a N+N
def exponentsAt (a N groupWidth:ℕ):ℕ:=symbolsAt a N+2*(groupWidth+1)
def coefficientsAt (a N groupWidth H K R G:ℕ):ℕ:=exponentsAt a N groupWidth+H*K*R*G
def sourceEnd (w n a N groupWidth H K R G:ℕ):ℕ:=coefficientsAt a N groupWidth H K R G+(n+1)*w

def sourceFile {w n:ℕ} (a N groupWidth H K R G:ℕ) (col:ℕ→ℕ) (bits:ℕ→Bool)
    (low high:ℕ) (ex:ℕ→ℕ→ℕ→ℕ) (c:Fin (n+1)→Word w):List Bool:=
  indexFile (a+1) N col++(flagFile N bits++
    ((BitStream.low (groupWidth+1) low []).reverse++
    ((BitStream.low (groupWidth+1) high []).reverse++(exponentFile H K R G ex++coefficientFile c))))

theorem raw {w n:ℕ} (a N groupWidth H K R G:ℕ) (col:ℕ→ℕ) (bits:ℕ→Bool)
    (low high:ℕ) (ex:ℕ→ℕ→ℕ→ℕ) (c:Fin (n+1)→Word w):
    let xs:=sourceFile a N groupWidth H K R G col bits low high ex c
    let m:=NativeBinary.memory xs
    xs.length=sourceEnd w n a N groupWidth H K R G ∧
    (∀j,j<N → view m ((a+1)*j) (a+1)=(BitStream.low (a+1) (col j) []).reverse) ∧
    (∀j,j<N → m (flagsAt a N+j:ℕ)=bits j) ∧
    view m (symbolsAt a N) (groupWidth+1)=(BitStream.low (groupWidth+1) low []).reverse ∧
    view m (symbolsAt a N+(groupWidth+1)) (groupWidth+1)=(BitStream.low (groupWidth+1) high []).reverse ∧
    (∀g,g<G → ∀r,r<R → ∀k,k<K →
      view m (exponentsAt a N groupWidth+(H*K*R)*g+(H*K)*r+H*k) H=
        (BitStream.low H (ex g r k) []).reverse) ∧
    view m (coefficientsAt a N groupWidth H K R G) ((n+1)*w)=coefficientFile c:=by
  let C:=indexFile (a+1) N col
  let X:=flagFile N bits
  let A:=(BitStream.low (groupWidth+1) low []).reverse
  let B:=(BitStream.low (groupWidth+1) high []).reverse
  let E:=exponentFile H K R G ex
  let F:=coefficientFile c
  let xs:=sourceFile a N groupWidth H K R G col bits low high ex c
  let m:=NativeBinary.memory xs
  have lc:C.length=N*(a+1):=index_length _ _ _
  have lx:X.length=N:=List.length_ofFn
  have la:A.length=groupWidth+1:=by simp only [A,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have lb:B.length=groupWidth+1:=by simp only [B,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have le_:E.length=H*K*R*G:=exponent_length _ _ _ _ _
  have lf:F.length=(n+1)*w:=bytes ..
  have whole:view m 0 (C++(X++(A++(B++(E++F))))).length=C++(X++(A++(B++(E++F)))):=memory_view xs
  obtain ⟨columns,rest1⟩:=view_split m 0 C (X++(A++(B++(E++F)))) whole
  obtain ⟨flags,rest2⟩:=view_split m (0+C.length) X (A++(B++(E++F))) rest1
  obtain ⟨first,rest3⟩:=view_split m (0+C.length+X.length) A (B++(E++F)) rest2
  obtain ⟨last,rest4⟩:=view_split m (0+C.length+X.length+A.length) B (E++F) rest3
  obtain ⟨exponents,coefficients⟩:=view_split m (0+C.length+X.length+A.length+B.length) E F rest4
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change (C++(X++(A++(B++(E++F))))).length=_
    simp only [List.length_append,lc,lx,la,lb,le_,lf,sourceEnd,coefficientsAt,exponentsAt,symbolsAt,flagsAt]
    ring
  · intro j hj
    have field_:=blocks_field (a+1) N 0 j (fun j=>(BitStream.low (a+1) (col j) []).reverse)
      (fun _=>by simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]) m hj columns
    simpa only [Nat.zero_add] using field_
  · intro j hj
    have f_:view m (N*(a+1)) N=List.ofFn (fun j:Fin N=>bits j.val):=by
      simpa only [Nat.zero_add,lc,lx] using flags
    exact view_field m _ N _ f_ ⟨j,hj⟩
  · simpa only [Nat.zero_add,lc,lx,la,symbolsAt,flagsAt] using first
  · simpa only [Nat.zero_add,lc,lx,la,lb,symbolsAt,flagsAt] using last
  · intro g hg r hr k hk
    have prefix_:0+C.length+X.length+A.length+B.length=exponentsAt a N groupWidth:=by
      rw [lc,lx,la,lb,exponentsAt,symbolsAt,flagsAt];omega
    rw [prefix_] at exponents
    exact exponent_field H K R G ex _ m exponents g r k hg hr hk
  · have prefix_:0+C.length+X.length+A.length+B.length+E.length=coefficientsAt a N groupWidth H K R G:=by
      rw [lc,lx,la,lb,le_,coefficientsAt,exponentsAt,symbolsAt,flagsAt];omega
    simpa only [prefix_,lf] using coefficients

#print axioms raw
end Paper7.NativeSourceProduct
