import Paper7.NativeMersenneSourcePin

/-! At the opposite group the only nonzero local term is the column
at physical position two. Other tiles and absent rows contribute zero. -/
namespace Paper7.NativeMersenne
open NativePhysicalSlots NativePackets NativeTiles FiniteTiles FinitePrecision NativeCauchy ModeLabels SelectedRows
open scoped BigOperators

def localAddress (a:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups)
    (i:Fin (((fullSheet a B).tile s 0).rows p g)):Word (a+1):=
    ((2^a+2-(rowSlots a s p g i).val.val:ℕ):Word (a+1))

theorem original_local (R:Type) [CommRing R] (a:ℕ) (ha:2<2^a) (s:Symbols B groups) (p:Fin B)
    (i:Fin (((fullSheet a B).tile s 0).rows p (s p false))) (t:Word (a+1)):
    localVal ((fullSheet a B).tile s 0) s t (1:R) p (s p false) i (sourceBit a s p (s p false))=
      probe R (origin a) t (localAddress a s p (s p false) i) 1:=by
  classical
  let L:=(fullSheet a B).tile s 0;let g:=s p false;let j:=oneColumn a ha s p
  have src_:src s p (0:Tile 0)=g:=by simp [src,digit,g]
  have bit:= (unique_one a ha s p j).mpr rfl
  rw [localVal,Finset.sum_eq_single (0:Tile 0),if_pos src_,tileValue,Finset.sum_eq_single j]
  · simp only [bitR,bit,if_true,mul_one,weights]
    congr 1;unfold address localAddress;rw [row_slot_,col_slot_,one_slot]
  · intro x _ neq
    have zero:sourceBit a s p g ⟨0,x⟩=false:=Bool.eq_false_iff.mpr (fun eq=>neq ((unique_one a ha s p x).mp eq))
    dsimp only [g] at zero;simp [zero,bitR]
  · simp
  · intro r _ neq;split
    · unfold tileValue;apply Finset.sum_eq_zero;intro x _
      have zero:sourceBit a s p g ⟨r,x⟩=false:=Bool.eq_false_iff.mpr (fun eq=>neq (selected_column a s p g r x eq).2.1)
      dsimp only [g] at zero;simp [zero,bitR]
    · rfl
  · simp

theorem actual_anchor (a:ℕ) (ha:0<a) (s:Symbols B groups) (p:Fin B) (g:Fin groups)
    (i:Fin (((fullSheet a B).tile s 0).rows p g)) (x:ℕ) (slot:(rowSlots a s p g i).val.val=2*x):
    anchor ((fullSheet a B).tile s 0) ha p g i (0:Tile 0)=rowAnchor a x:=by
  unfold anchor rowAnchor;rw [row_slot_,slot];simp

theorem actual_mode (R:Type) [CommRing R] (a:ℕ) (ha:0<a) (s:Symbols B groups) (p:Fin B) (g:Fin groups)
    (i:Fin (((fullSheet a B).tile s 0).rows p g)) (x b:ℕ) (slot:(rowSlots a s p g i).val.val=2*x):
    coefAt ((fullSheet a B).tile s 0) ha (rootPoint a) (1:R) p g i (0:Tile 0) b=
      mode (origin a) (rootPoint a) (rowAnchor a x) 2 b (1:R):=by
  have pos:(rowSlots a s p g i).val.val<2^a:=(rowSlots a s p g i).val.isLt
  have odd_:Odd (gap (rootPoint a) (rowAnchor a x)):=⟨x,even_row a x ha (slot ▸ pos)⟩
  rw [coefAt,actual_anchor a ha s p g i x slot,odd_gap_content odd_];rfl

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.original_local
#print axioms Paper7.NativeMersenne.actual_mode
