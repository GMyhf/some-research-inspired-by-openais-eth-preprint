import Paper7.NativeSourceProductLayout

/-! On the actual finite input, unpack physical columns and create the
ring unit while retaining every original source bit and generated index. -/
namespace Paper7.NativeSourceProduct
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def initialRows (v:Fin 13→ℕ):List Row:=
  NativeGeometryUnpack.loopRows (v 4+1) (v 3-v 4) 0 (inputEnd v) (tileBase v) (v 5)++
    PermissionJetSeedFile.full (v 0) (v 1*(v 2+1)) (zeroBase v) (accumulator v)

theorem program_split (v:Fin 13→ℕ):machineFamily.rows v=
    initialRows v++groupFamily.rows (Family.Window.args groupParameters v):=by
  rw [machine_rows,initialRows,List.append_assoc]

theorem prepared (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell a d N K H R half groupWidth group G:ℕ) (col index tile:ℕ→ℕ) (bits:ℕ→Bool)
    (low high:ℕ) (ex:ℕ→ℕ→ℕ→ℕ) (small:d<a)
    (tileBound:∀j,j<N → tile j<2^(d+1)) (indexBound:∀j,j<N → index j<2^(a-d))
    (physical:∀j,j<N → col j=tile j+2^(d+1)*index j):
    let v:Fin 13→ℕ:=![w,ell,n,a,d,N,K,H,R,half,groupWidth,group,G]
    let xs:=sourceFile a N groupWidth H K R G col bits low high ex
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
    let m:=NativeBinary.memory xs
    let out:=rows 0 m (initialRows v)
    (∀j:ℕ,j < inputEnd v → out j=m j) ∧
    view out (inputEnd v) (N*(a+1))=NativeMoment.indexFile (a+1) N index ∧
    view out (tileBase v) (N*(d+1))=NativeMoment.indexFile (d+1) N tile ∧
      rep f hm degree out (accumulator v) (1:AlgebraWord f w ell):=by
  let v:Fin 13→ℕ:=![w,ell,n,a,d,N,K,H,R,half,groupWidth,group,G]
  let xs:=sourceFile a N groupWidth H K R G col bits low high ex
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  let m:=NativeBinary.memory xs
  let mid:=rows 0 m (NativeGeometryUnpack.loopRows (d+1) (a-d) 0 (inputEnd v) (tileBase v) N)
  have input:=raw a N groupWidth H K R G col bits low high ex (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have width:d+1+(a-d)=a+1:=by omega
  have inputfit:0+(a+1)*N ≤ inputEnd v:=by
    change 0+(a+1)*N≤sourceEnd w n a N groupWidth H K R G
    simp only [sourceEnd,coefficientsAt,exponentsAt,symbolsAt,flagsAt,Nat.mul_comm (a+1) N]
    omega
  have banks:inputEnd v+(a+1)*N≤tileBase v:=by
    change inputEnd v+(a+1)*N ≤ inputEnd v+N*(a+1)
    rw [Nat.mul_comm (a+1) N]
  have columns:∀j,j<N → view m (0+(a+1)*j) (a+1)=
      (BitStream.low (a+1) (tile j+2^(d+1)*index j) []).reverse:=by
    intro j hj
    simpa only [Nat.zero_add,physical j hj] using input.2.1 j hj
  have unpacked:=NativeGeometryUnpack.loop_value (d+1) (a-d) 0 (inputEnd v) (tileBase v) N tile index m
    tileBound indexBound
  rw [width] at unpacked
  have first:=unpacked inputfit banks columns
  have initialized:=PermissionJetRingOne.initialized f hm degree w ell (zeroBase v) (accumulator v) mid le_rfl
  have inputFits:inputEnd v≤zeroBase v:=by
    simp only [zeroBase,maskedBase,tileBase];omega
  have indexFits:inputEnd v+N*(a+1)≤zeroBase v:=by
    change inputEnd v+N*(a+1)≤(inputEnd v+N*(a+1)+N*(d+1))+H
    omega
  have tileFits:tileBase v+N*(d+1)≤zeroBase v:=by
    change tileBase v+N*(d+1)≤tileBase v+N*(d+1)+H
    omega
  dsimp only
  rw [initialRows,rows_append]
  refine ⟨fun j hj=>(initialized.1 j (lt_of_lt_of_le hj inputFits)).trans (first.1 j hj),?_,?_,initialized.2⟩
  · apply Eq.trans ?_ first.2.1
    apply view_congr;intro j hj
    exact initialized.1 _ (by change inputEnd v+j<zeroBase v;omega)
  · apply Eq.trans ?_ first.2.2
    apply view_congr;intro j hj
    exact initialized.1 _ (by change tileBase v+j<zeroBase v;omega)

#print axioms prepared
end Paper7.NativeSourceProduct
