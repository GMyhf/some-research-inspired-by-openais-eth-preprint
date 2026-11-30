import Paper7.NativeMersennePhysicalSlots

/-! The selected input is one physical pinned column at slot two. Its
original source moment is one at every exponent. All other column bits
in this packet are zero, including every local bit of the target group. -/
namespace Paper7.NativeMersenne
open NativePhysicalSlots NativePackets NativeTiles FiniteTiles FinitePrecision NativeCauchy ModeLabels SelectedRows
open scoped BigOperators

def sourceBit (a:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups)
    (i:Cols ((fullSheet a B).tile s 0) p g):Bool:=decide ((colSlots a s p g i.1 i.2).val.val=2)

theorem selected_column (a:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups) (r:Tile 0)
    (j:Fin (((fullSheet a B).tile s 0).cols p g r)) (h:sourceBit a s p g ⟨r,j⟩=true):
    g=s p false ∧ r=0 ∧ ((fullSheet a B).tile s 0).indices p g r j=1:=by
  have num:(colSlots a s p g r j).val.val=2:=of_decide_eq_true h
  obtain ⟨grp,res⟩:=(colSlots a s p g r j).property
  have ra:=congrArg Fin.val res
  change (colSlots a s p g r j).val.val%2=r.val at ra
  rw [num] at ra
  have group:g=s p false:=by rw [←grp,colTag,digit,num];rfl
  refine ⟨group,Fin.ext (by change r.val=0;omega),?_⟩;rw [col_index,num]

def oneColumn (a:ℕ) (ha:2<2^a) (s:Symbols B groups) (p:Fin B):
    Fin (((fullSheet a B).tile s 0).cols p (s p false) (0:Tile 0)):=
  (colSlots a s p (s p false) 0).symm ⟨⟨2,ha⟩,by simp [colTag,digit],by apply Fin.ext;change (2:ℕ)%2=0;decide⟩

theorem one_slot (a:ℕ) (ha:2<2^a) (s:Symbols B groups) (p:Fin B):
    (colSlots a s p (s p false) 0 (oneColumn a ha s p)).val.val=2:=by simp [oneColumn]

theorem unique_one (a:ℕ) (ha:2<2^a) (s:Symbols B groups) (p:Fin B)
    (j:Fin (((fullSheet a B).tile s 0).cols p (s p false) (0:Tile 0))):
    sourceBit a s p (s p false) ⟨0,j⟩=true ↔ j=oneColumn a ha s p:=by
  constructor
  · intro h;apply (colSlots a s p (s p false) 0).injective;apply Subtype.ext;apply Fin.ext
    exact (of_decide_eq_true h).trans (one_slot a ha s p).symm
  · rintro rfl;exact decide_eq_true (one_slot a ha s p)

theorem source_moment (R:Type) [CommRing R] (a:ℕ) (ha:2<2^a) (s:Symbols B groups) (p:Fin B) (b:ℕ):
    measurement ((fullSheet a B).tile s 0) (R:=R) p (s p false) 0 b (sourceBit a s p (s p false))=1:=by
  classical
  let j:=oneColumn a ha s p
  have bit:= (unique_one a ha s p j).mpr rfl
  have idx:((fullSheet a B).tile s 0).indices p (s p false) 0 j=1:=(selected_column a s p _ _ j bit).2.2
  rw [measurement,Finset.sum_eq_single j]
  · simp [idx,bitR,bit]
  · intro x _ neq
    have zero:sourceBit a s p (s p false) ⟨0,x⟩=false:=Bool.eq_false_iff.mpr (fun h=>neq ((unique_one a ha s p x).mp h))
    simp [zero,bitR]
  · simp

theorem no_local (R:Type) [CommRing R] (a:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups)
    (neq:g≠s p false) (i:Fin (((fullSheet a B).tile s 0).rows p g)) (t:Word (a+1)):
    localVal ((fullSheet a B).tile s 0) s t (1:R) p g i (sourceBit a s p g)=0:=by
  classical
  unfold localVal;apply Finset.sum_eq_zero;intro r _
  split
  · unfold tileValue;apply Finset.sum_eq_zero;intro j _
    have zero:sourceBit a s p g ⟨r,j⟩=false:=Bool.eq_false_iff.mpr (fun h=>neq (selected_column a s p g r j h).1)
    simp [zero,bitR]
  · rfl

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.source_moment
#print axioms Paper7.NativeMersenne.no_local
