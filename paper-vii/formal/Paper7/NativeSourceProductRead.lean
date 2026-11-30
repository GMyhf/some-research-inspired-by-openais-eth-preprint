import Paper7.NativeSourceProductData

/-! A full original source prefix supplies the physical column/bit bank,
coefficient bank, and every original exponent field on the same tape. -/
namespace Paper7.NativeSourceProduct
open NativeBinary NativeMoment FinitePrecision PermissionCoordinateInput

theorem read_sections {w n:ℕ} (a N groupWidth H K R G:ℕ) (col:ℕ→ℕ) (bits:ℕ→Bool)
    (low high:ℕ) (ex:ℕ→ℕ→ℕ→ℕ) (c:Fin (n+1)→Word w) (m:ℤ→Bool)
    (source:view m 0 (sourceEnd w n a N groupWidth H K R G)=sourceFile a N groupWidth H K R G col bits low high ex c):
    view m 0 (N*(a+1)+N)=indexFile (a+1) N col++flagFile N bits ∧
    view m (coefficientsAt a N groupWidth H K R G) ((n+1)*w)=coefficientFile c ∧
    (∀g,g<G → ∀r,r<R → ∀k,k<K →
      view m (exponentsAt a N groupWidth+(H*K*R)*g+(H*K)*r+H*k) H=
        (BitStream.low H (ex g r k) []).reverse):=by
  let C:=indexFile (a+1) N col
  let X:=flagFile N bits
  let A:=(BitStream.low (groupWidth+1) low []).reverse
  let B:=(BitStream.low (groupWidth+1) high []).reverse
  let E:=exponentFile H K R G ex
  let F:=coefficientFile c
  have lc:C.length=N*(a+1):=index_length _ _ _
  have lx:X.length=N:=List.length_ofFn
  have la:A.length=groupWidth+1:=by simp only [A,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have lb:B.length=groupWidth+1:=by simp only [B,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have le_:E.length=H*K*R*G:=exponent_length _ _ _ _ _
  have lf:F.length=(n+1)*w:=bytes ..
  have len:=(raw a N groupWidth H K R G col bits low high ex c).1
  have whole:view m 0 (C++(X++(A++(B++(E++F))))).length=C++(X++(A++(B++(E++F)))):=by
    change view m 0 (sourceFile a N groupWidth H K R G col bits low high ex c).length=_
    rw [len]
    exact source
  obtain ⟨columns,rest1⟩:=view_split m 0 C (X++(A++(B++(E++F)))) whole
  obtain ⟨flags,rest2⟩:=view_split m (0+C.length) X (A++(B++(E++F))) rest1
  obtain ⟨_,rest3⟩:=view_split m (0+C.length+X.length) A (B++(E++F)) rest2
  obtain ⟨_,rest4⟩:=view_split m (0+C.length+X.length+A.length) B (E++F) rest3
  obtain ⟨exponents,coefficients⟩:=view_split m (0+C.length+X.length+A.length+B.length) E F rest4
  refine ⟨?_,?_,?_⟩
  · change view m 0 (N*(a+1)+N)=C++X
    rw [←lc,←lx,view_append,columns,flags]
  · have start:0+C.length+X.length+A.length+B.length+E.length=coefficientsAt a N groupWidth H K R G:=by
      rw [lc,lx,la,lb,le_,coefficientsAt,exponentsAt,symbolsAt,flagsAt];omega
    simpa only [start,lf] using coefficients
  · intro g hg r hr k hk
    have start:0+C.length+X.length+A.length+B.length=exponentsAt a N groupWidth:=by
      rw [lc,lx,la,lb,exponentsAt,symbolsAt,flagsAt];omega
    rw [start] at exponents
    exact exponent_field H K R G ex _ m exponents g r k hg hr hk

#print axioms read_sections
end Paper7.NativeSourceProduct
