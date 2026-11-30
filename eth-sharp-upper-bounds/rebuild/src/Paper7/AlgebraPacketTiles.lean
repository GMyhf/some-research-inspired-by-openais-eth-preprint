import Paper7.AlgebraExactTile
import Paper7.AlgebraPacketDeformation
import Paper7.AlgebraPacketContraction

/-! Real finite tile coordinates for the exact Appendix D expansion.
The lists may omit arbitrary physical slots. Rows and columns are
reindexed by the actual bijections used to build child port sets. -/

namespace Paper7.NativeTiles

open FinitePrecision NativePackets NativeDeformation NativeExactTile NativePacketSum Finset
open scoped BigOperators

variable {a B d groups : ℕ} {K : Type} [Field K] [CharZero K]

structure TileMap (P : Layout a B) (d groups : ℕ) where
  rows : Fin B→Fin groups→ℕ
  cols : Fin B→Fin groups→Fin (2^(d+1))→ℕ
  rowAt : (p : Fin B)→((g : Fin groups) × Fin (rows p g)) ≃ Fin (P.rows p)
  colAt : (p : Fin B)→((g : Fin groups) × (r : Fin (2^(d+1))) × Fin (cols p g r)) ≃ Fin (P.cols p)
  indices : (p : Fin B)→(g : Fin groups)→(r : Fin (2^(d+1)))→Fin (cols p g r) ↪ ℕ
  physical : ∀p g r j,(P.colSlot p (colAt p ⟨g,r,j⟩)).val=r.val+2^(d+1)*indices p g r j

variable {P : Layout a B} (L : TileMap P d groups)

abbrev Gp := Fin groups
abbrev Blk := Fin B × Fin groups
abbrev RowBits (g : Fin groups) := (p:Fin B)→Fin (L.rows p g)→Bool
abbrev ColBits (g : Fin groups) := (p:Fin B)→(r:Fin (2^(d+1)))→Fin (L.cols p g r)→Bool
abbrev Bits (g : Fin groups) := RowBits L g × ColBits L g

def parts (y : Y P) (x : Xbits P) (g : Fin groups) : Bits L g :=
  (fun p i => y p (L.rowAt p ⟨g,i⟩),fun p r j => x p (L.colAt p ⟨g,r,j⟩))

def joinR (x : (g : Fin groups)→Bits L g) : Y P :=
  fun p i => let v := (L.rowAt p).symm i; (x v.1).1 p v.2

def joinC (x : (g : Fin groups)→Bits L g) : Xbits P :=
  fun p j => let v := (L.colAt p).symm j; (x v.1).2 p v.2.1 v.2.2

theorem joinR_at (x : (g:Fin groups)→Bits L g) (p g i) :
    joinR L x p (L.rowAt p ⟨g,i⟩)=(x g).1 p i :=
  congrArg (fun v : (g : Fin groups) × Fin (L.rows p g) => (x v.1).1 p v.2) ((L.rowAt p).symm_apply_apply ⟨g,i⟩)

theorem joinC_at (x : (g:Fin groups)→Bits L g) (p g r j) :
    joinC L x p (L.colAt p ⟨g,r,j⟩)=(x g).2 p r j :=
  congrArg (fun v : (g : Fin groups) × (r : Fin (2^(d+1))) × Fin (L.cols p g r) => (x v.1).2 p v.2.1 v.2.2)
    ((L.colAt p).symm_apply_apply ⟨g,r,j⟩)

def bitEquiv : ((g : Fin groups)→Bits L g) ≃ Xbits P × Y P where
  toFun z := (joinC L z,joinR L z)
  invFun z := parts L z.2 z.1
  left_inv z := by
    funext g; apply Prod.ext
    · funext p i; exact joinR_at L z p g i
    · funext p r j; exact joinC_at L z p g r j
  right_inv z := by
    apply Prod.ext
    · funext p j; exact congrArg (z.1 p) ((L.colAt p).apply_symm_apply j)
    · funext p i; exact congrArg (z.2 p) ((L.rowAt p).apply_symm_apply i)

abbrev Opp (g : Fin groups) := {h : Fin groups // h≠g}
abbrev Modes (b : Blk (B:=B) (groups:=groups)) := (h : Opp b.2) × (r : Fin (2^(d+1))) × Fin (L.cols b.1 h.val r)

def source (b : Blk (B:=B) (groups:=groups)) (s : Modes L b) : Fin groups := s.1.val

private def colBit (b : Bool) : K := if b then 1 else 0

noncomputable def modeValue (b : Blk (B:=B) (groups:=groups)) (s : Modes L b) (x : Bits L (source L b s)) : K :=
  measurement (L.indices b.1 s.1.val s.2.1) (fun j => colBit ((x.2) b.1 s.2.1 j)) s.2.2

noncomputable def modeCoeff (W : MatrixEntry P K) (b : Blk (B:=B) (groups:=groups)) (i : Fin (L.rows b.1 b.2)) (s : Modes L b) : K :=
  coefficient (L.indices b.1 s.1.val s.2.1)
    (fun j => W b.1 (L.rowAt b.1 ⟨b.2,i⟩) (L.colAt b.1 ⟨s.1.val,s.2.1,j⟩)) s.2.2

noncomputable def localForm (W : MatrixEntry P K) (b : Blk (B:=B) (groups:=groups)) (i : Fin (L.rows b.1 b.2)) (x : Bits L b.2) : K :=
  ∑r,∑j,W b.1 (L.rowAt b.1 ⟨b.2,i⟩) (L.colAt b.1 ⟨b.2,r,j⟩)*colBit (x.2 b.1 r j)

omit [CharZero K] in
private theorem other_sum (g : Fin groups) (f : Fin groups→K) : (∑h,f h)=f g+∑h:Opp g,f h.val := by
  rw [←add_sum_erase univ f (mem_univ g)]
  congr 1
  exact sum_subtype (p:=fun x : Fin groups => x≠g) (univ.erase g) (by simp) f

theorem reconstruct (W : MatrixEntry P K) (b : Blk (B:=B) (groups:=groups)) (i : Fin (L.rows b.1 b.2))
    (x : (g:Fin groups)→Bits L g) :
    form P W b.1 (joinC L x b.1) (L.rowAt b.1 ⟨b.2,i⟩)=
      localForm L W b i (x b.2)+∑s:Modes L b,modeCoeff L W b i s*modeValue L b s (x (source L b s)) := by
  classical
  let p := b.1
  let k := L.rowAt p ⟨b.2,i⟩
  let v (g : Fin groups) (r : Fin (2^(d+1))) (j : Fin (L.cols p g r)) := W p k (L.colAt p ⟨g,r,j⟩)
  let xval (g : Fin groups) (r : Fin (2^(d+1))) (j : Fin (L.cols p g r)) : K := colBit ((x g).2 p r j)
  have he : form P W p (joinC L x p) k=∑g,∑r,∑j,v g r j*xval g r j := by
    rw [form,←(L.colAt p).sum_comp (fun j => if joinC L x p j then W p k j else 0),Fintype.sum_sigma]
    apply sum_congr rfl; intro g _; rw [Fintype.sum_sigma]
    apply sum_congr rfl; intro r _; apply sum_congr rfl; intro j _
    simp only [joinC_at,v,xval,colBit]
    split <;> simp
  change form P W p (joinC L x p) k=_
  rw [he,other_sum b.2,Fintype.sum_sigma]
  congr 1
  apply sum_congr rfl; intro s _; rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro r _
  exact interpolate_row (L.indices p s.val r) (v s.val r) (xval s.val r)

noncomputable def rowPoly (W : MatrixEntry P K) (b : Blk (B:=B) (groups:=groups)) (x : Bits L b.2) : MvPolynomial (Modes L b) K :=
  ∏i,literal (x.1 b.1 i) (affine (localForm L W b i x) (modeCoeff L W b i))

theorem row_eval (W : MatrixEntry P K) (b : Blk (B:=B) (groups:=groups)) (x : (g:Fin groups)→Bits L g) :
    MvPolynomial.eval (fun s => modeValue L b s (x (source L b s))) (rowPoly L W b (x b.2))=
      ∏i,if (x b.2).1 b.1 i then form P W b.1 (joinC L x b.1) (L.rowAt b.1 ⟨b.2,i⟩)
        else 1-form P W b.1 (joinC L x b.1) (L.rowAt b.1 ⟨b.2,i⟩) := by
  simp only [rowPoly,map_prod,literal,apply_ite (MvPolynomial.eval _),map_sub,map_one,affine,map_add,map_sum,map_mul,
    MvPolynomial.eval_C,MvPolynomial.eval_X,reconstruct]

omit [CharZero K] in
theorem row_degree (W : MatrixEntry P K) (b : Blk (B:=B) (groups:=groups)) (x : Bits L b.2) :
    (rowPoly L W b x).totalDegree≤L.rows b.1 b.2 := by
  apply (MvPolynomial.totalDegree_finset_prod ..).trans
  calc
    _≤∑_i:Fin (L.rows b.1 b.2),1 := by
      apply sum_le_sum; intro i _
      unfold literal
      split
      · exact NativePacketSum.affine_degree .. 
      · exact (MvPolynomial.totalDegree_sub ..).trans (max_le (by simp) (NativePacketSum.affine_degree ..))
    _=_ := by simp

theorem total_rows : (∑b:Blk (B:=B) (groups:=groups),L.rows b.1 b.2)=wires P := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro p _
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (L.rowAt p)

#print axioms bitEquiv
#print axioms reconstruct
#print axioms row_eval
#print axioms row_degree
#print axioms total_rows

end Paper7.NativeTiles
