import Paper7.FinitePrecisionNativePackets
import Paper7.FinitePrecisionCreatedFactors

/-! Actual immutable root tables, packet addresses, source deformed sums,
all individual probes, and all retained coefficient lists. -/

namespace Paper7.RootProbes

open FinitePrecision CreatedFactors ProductContraction NativeCauchy NativePackets Polynomial TruncatedProbeMenu
open scoped Polynomial BigOperators

variable {a B p b:ℕ} (G:Layout a B) {R S V U:Type} [CommRing R] [CommRing S]
  [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]

theorem deformation_map (φ:R→+*S) (A:Y G→R) (D:Xbits G→R) (K:MatrixEntry G R) :
    φ (deformation G A D K)=deformation G (fun y=>φ (A y)) (fun x=>φ (D x)) (fun k i j=>φ (K k i j)) := by
  simp only [deformation,form,map_sum,map_prod,map_mul,map_sub,map_one,apply_ite φ,map_zero]

variable (left:Row G→V) (right:Col G→U)
  (T:Tables left Bool (Word p)) (W:Tables right Bool (Word p))

def rowValue (R:Type) [CommRing R] (y:Y G) : R :=
  sideRaw (R:=R) left T (fun i=>y i.1 i.2)
def colValue (R:Type) [CommRing R] (x:Xbits G) : R :=
  sideRaw (R:=R) right W (fun j=>x j.1 j.2)

def rowData (R:Type) [CommRing R] (b:ℕ) : RowUnary G R := fun k i h=>(port left T b ⟨k,i⟩ h:ℤ)
def colData (R:Type) [CommRing R] (b:ℕ) : ColUnary G R := fun k j h=>(port right W b ⟨k,j⟩ h:ℤ)

noncomputable def localPolynomial (R:Type) [CommRing R] (t:Word (a+1)) :=
  deformation G (fun y=>C (rowValue G left T R y)) (fun x=>C (colValue G right W R x))
    (fun _ i j=>localKernel R (origin a) t (address G i j))

noncomputable def sourcePolynomial :=
  deformation G (fun y=>C (rowValue G left T ℚ y)) (fun x=>C (colValue G right W ℚ x))
    (fun _ i j=>original (origin a) (address G i j))

omit [DecidableEq V] [DecidableEq U] in
theorem source_chart (t:Word (a+1)) :
    (sourcePolynomial G left right T W).comp (C (node (origin a) t:ℚ)+C ((2^(a+1):ℕ):ℚ)*X)=
      localPolynomial G left right T W ℚ t := by
  change (compRingHom _) (deformation G _ _ _)=_
  rw [deformation_map]
  change deformation G (fun y=>(C _).comp _) (fun x=>(C _).comp _)
    (fun _ i j=>(original _ (address G i j)).comp _)=_
  simp only [C_comp,original_at_chart,localPolynomial]

omit [DecidableEq V] [DecidableEq U] in
theorem local_change (φ:Base→+*R) (t:Word (a+1)) :
    (localPolynomial G left right T W Base t).map φ=localPolynomial G left right T W R t := by
  change (mapRingHom φ) (deformation G _ _ _)=_
  rw [deformation_map]
  change deformation G (fun y=>(C (rowValue G left T Base y)).map φ)
    (fun x=>(C (colValue G right W Base x)).map φ)
    (fun _ i j=>(localKernel Base (origin a) t (address G i j)).map φ)=_
  have hr (y:Y G) : (C (rowValue G left T Base y)).map φ=C (rowValue G left T R y) := by
    rw [Polynomial.map_C];simp only [rowValue,sideRaw,map_prod,map_natCast]
  have hc (x:Xbits G) : (C (colValue G right W Base x)).map φ=C (colValue G right W R x) := by
    rw [Polynomial.map_C];simp only [colValue,sideRaw,map_prod,map_natCast]
  simp only [hr,hc,localized_kernel,localPolynomial]

theorem row_factor (φ:Base→+*R) (ht:∀v,Valid b (T v)) (hd:∀v,0<Fintype.card (Ports left v)) (y:Y G) :
    rowValue G left T R y=sideScalar left T b *∏k,∏i,rowData G left T R b k i (y k i) := by
  rw [rowValue,side_reassemble φ left T ht hd,Fintype.prod_sigma]
  rfl

theorem col_factor (φ:Base→+*R) (hw:∀u,Valid b (W u)) (hd:∀u,0<Fintype.card (Ports right u)) (x:Xbits G) :
    colValue G right W R x=sideScalar right W b *∏k,∏j,colData G right W R b k j (x k j) := by
  rw [colValue,side_reassemble φ right W hw hd,Fintype.prod_sigma]
  rfl

noncomputable def getProbe (R:Type) [CommRing R] (b:ℕ) (t:Word (a+1)) (z:R) :=
  (sideScalar (R:=R) left T b*sideScalar (R:=R) right W b)*
    small G (rowData G left T R b) (colData G right W R b) (weights G t z)

theorem local_factor (φ:Base→+*R) (t:Word (a+1)) (ht:∀v,Valid b (T v)) (hw:∀u,Valid b (W u))
    (hl:∀v,0<Fintype.card (Ports left v)) (hr:∀u,0<Fintype.card (Ports right u)) :
    localPolynomial G left right T W R t=C (sideScalar left T b*sideScalar right W b)*
      packetPoly G t (rowData G left T R b) (colData G right W R b) := by
  have er (y:Y G) : C (rowValue G left T R y)=C (sideScalar (R:=R) left T b)*
      ∏k,∏i,C (rowData G left T R b k i (y k i)) := by
    rw [row_factor G left T φ ht hl y];simp only [map_mul,map_prod]
  have ec (x:Xbits G) : C (colValue G right W R x)=C (sideScalar (R:=R) right W b)*
      ∏k,∏j,C (colData G right W R b k j (x k j)) := by
    rw [col_factor G right W φ hw hr x];simp only [map_mul,map_prod]
  unfold localPolynomial packetPoly
  simp only [er,ec,map_mul]
  exact factor_deformation G _ _ (fun k i v=>C (rowData G left T R b k i v))
    (fun k j v=>C (colData G right W R b k j v))
    (fun _ i j=>localKernel R (origin a) t (address G i j))

theorem getProbe_correct (φ:Base→+*R) (t:Word (a+1)) (ht:∀v,Valid b (T v)) (hw:∀u,Valid b (W u))
    (hl:∀v,0<Fintype.card (Ports left v)) (hr:∀u,0<Fintype.card (Ports right u)) (z:R) :
    getProbe G left right T W R b t z=(localPolynomial G left right T W R t).eval z := by
  rw [local_factor G left right T W φ t ht hw hl hr,eval_mul,eval_C,packet_eval,getProbe]

theorem getJet_correct (φ:Base→+*R) (t:Word (a+1)) (ht:∀v,Valid b (T v)) (hw:∀u,Valid b (W u))
    (hl:∀v,0<Fintype.card (Ports left v)) (hr:∀u,0<Fintype.card (Ports right u))
    (z:Fin (wires G*(2^(a+1)-1)+1)→R) (hz:NativeProbes.Separated z) (q:ℕ) :
    NativeProbes.retain z (fun i=>getProbe G left right T W R b t (z i)) q=
      (fun k:Fin q=>(localPolynomial G left right T W R t).coeff k) := by
  rw [local_factor G left right T W φ t ht hw hl hr]
  exact retained G t _ _ _ z hz q

#print axioms source_chart
#print axioms local_change
#print axioms getProbe_correct
#print axioms getJet_correct

end Paper7.RootProbes
