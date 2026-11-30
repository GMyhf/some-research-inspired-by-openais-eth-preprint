import Paper7.AlgebraPacketTiles

/-! The exact group contractions of a fixed sparse-layout deformation,
allowing arbitrary inherited tables over any scalar algebra. -/

namespace Paper7.NativeTiles

open Finset NativePackets NativePacketSum MvPolynomial
open scoped BigOperators

variable {a B d groups : ℕ} {P : Layout a B} (L : TileMap P d groups)
variable {K R : Type} [Field K] [CharZero K] [CommRing R]

def splitRows (y : Y P) (g : Fin groups) : RowBits L g := fun p i => y p (L.rowAt p ⟨g,i⟩)
def splitCols (x : Xbits P) (g : Fin groups) : ColBits L g := fun p r j => x p (L.colAt p ⟨g,r,j⟩)

def inherited (A : (g : Fin groups)→RowBits L g→R) (D : (g : Fin groups)→ColBits L g→R)
    (g : Fin groups) (w : Bits L g) := A g w.1 * D g w.2

noncomputable def mappedRow (φ : K→+*R) (W : MatrixEntry P K) (b : Blk (B:=B) (groups:=groups)) (x : Bits L b.2) :=
  MvPolynomial.map φ (rowPoly L W b x)

noncomputable def childValue (φ : K→+*R) (W : MatrixEntry P K) (A : (g:Fin groups)→RowBits L g→R)
    (D : (g:Fin groups)→ColBits L g→R) (β : Pick (Modes L) (wires P)) (g : Fin groups) :=
  child Prod.snd (source L) (mappedRow L φ W) (fun b i x => φ (modeValue L b i x)) (inherited L A D) β g

omit [CharZero K] in
private theorem eval_mapped {I : Type} (φ : K→+*R) (u : I→K) (Q : MvPolynomial I K) :
    eval (fun i => φ (u i)) (map φ Q)=φ (eval u Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,map_X,eval_X,hf]

omit [CharZero K] in
private theorem form_map (φ : K→+*R) (W : MatrixEntry P K) (p : Fin B) (x : Fin (P.cols p)→Bool) (i : Fin (P.rows p)) :
    form P (fun p i j => φ (W p i j)) p x i=φ (form P W p x i) := by simp [form,apply_ite φ]

omit [CharZero K] in
private theorem mapped_degree {I : Type} (φ : K→+*R) (U : MvPolynomial I K) : (map φ U).totalDegree≤U.totalDegree := by
  exact Finset.sup_mono (support_map_subset φ U)

theorem group_step (φ : K→+*R) (W : MatrixEntry P K) (A : (g:Fin groups)→RowBits L g→R)
    (D : (g:Fin groups)→ColBits L g→R) :
    deformation P (fun y => ∏g,A g (splitRows L y g)) (fun x => ∏g,D g (splitCols L x g))
      (fun p i j => φ (W p i j)) =
      ∑β:Pick (Modes L) (wires P),if totalDegreeOf β≤wires P then ∏g,childValue L φ W A D β g else 0 := by
  classical
  rw [show (∑β:Pick (Modes L) (wires P),if totalDegreeOf β≤wires P then ∏g,childValue L φ W A D β g else 0)=
      ∑z : (g:Fin groups)→Bits L g,(∏g,inherited L A D g (z g))*∏b,
        eval (fun i => φ (modeValue L b i (z (source L b i)))) (mappedRow L φ W b (z b.2)) from
    (NativePacketSum.exact Prod.snd (source L) (mappedRow L φ W) (fun b i x => φ (modeValue L b i x))
      (inherited L A D) (fun b => L.rows b.1 b.2) (fun b x => (mapped_degree _ _).trans (row_degree L W b x)) _
      (total_rows L).le).symm]
  unfold deformation
  rw [←Fintype.sum_prod_type']
  rw [←(bitEquiv L).sum_comp]
  apply sum_congr rfl; intro z _
  have hr (g:Fin groups) : splitRows L (joinR L z) g=(z g).1 := by funext p i; exact joinR_at L z p g i
  have hc (g:Fin groups) : splitCols L (joinC L z) g=(z g).2 := by funext p r j; exact joinC_at L z p g r j
  change (∏g,A g (splitRows L (joinR L z) g))*(∏g,D g (splitCols L (joinC L z) g))*
    (∏p,∏i,if joinR L z p i then form P (fun p i j => φ (W p i j)) p (joinC L z p) i
      else 1-form P (fun p i j => φ (W p i j)) p (joinC L z p) i)=_
  simp_rw [hr,hc,inherited,prod_mul_distrib]
  congr 1
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl; intro p _
  rw [←(L.rowAt p).prod_comp,Fintype.prod_sigma]
  apply prod_congr rfl; intro g _
  rw [mappedRow,eval_mapped,row_eval,map_prod]
  apply prod_congr rfl; intro i _
  simp only [joinR_at,form_map,apply_ite φ,map_sub,map_one]

#print axioms group_step

end Paper7.NativeTiles
