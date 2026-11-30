import Paper7.NativeMersenneRootGeometry
import Paper7.NativePhysicalTileSheet

/-! Positive full matching packets are read in their original physical
row/column order. The actual tile enumeration gives slot r+2j and its
exact group, even after all 64 labels have been inserted. -/
namespace Paper7.NativeMersenne
open NativePhysicalSlots NativePackets NativeTiles FiniteTiles FinitePrecision NativeCauchy ModeLabels

def fullSheet (a B:ℕ):Sheet a B:=⟨fun _ _=>true⟩

def rowSlots (a:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups):
    Fin (((fullSheet a B).tile s 0).rows p g) ≃ {x:Fin (2^a) // rowTag s 0 p x=g} where
  toFun i:=⟨physical (rowMask (fullSheet a B) s 0 p g) i,(masked _ _ _ i).2⟩
  invFun x:=ordinal (rowMask (fullSheet a B) s 0 p g) x.val (by simp [rowMask,mask,fullSheet,x.property])
  left_inv i:=ordinal_occupied ..
  right_inv x:=Subtype.ext (occupied_ordinal ..)

def colSlots (a:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups) (r:Tile 0):
    Fin (((fullSheet a B).tile s 0).cols p g r) ≃ {x:Fin (2^a) // colTag s 0 p x=g ∧ residue 0 x=r} where
  toFun i:=by
    let x:=physical (tileMask (fullSheet a B) s 0 p g r) i
    have h:=masked (colMask (fullSheet a B) s 0 p g) (residue 0) r i
    refine ⟨x,?_,h.2⟩;simpa only [colMask,mask,fullSheet,Bool.true_and,decide_eq_true_eq] using h.1
  invFun x:=ordinal (tileMask (fullSheet a B) s 0 p g r) x.val (by simp [tileMask,colMask,mask,fullSheet,x.property.1,x.property.2])
  left_inv i:=ordinal_occupied ..
  right_inv x:=Subtype.ext (occupied_ordinal ..)

theorem row_slot_ (a:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups) (i:Fin (((fullSheet a B).tile s 0).rows p g)):
    (fullSheet a B).layout.rowSlot p (((fullSheet a B).tile s 0).rowAt p ⟨g,i⟩)=(rowSlots a s p g i).val:=row_slot ..

theorem col_slot_ (a:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups) (r:Tile 0) (i:Fin (((fullSheet a B).tile s 0).cols p g r)):
    (fullSheet a B).layout.colSlot p (((fullSheet a B).tile s 0).colAt p ⟨g,r,i⟩)=(colSlots a s p g r i).val:=by
  change physical _ (includeSlot _ _ ⟨g,includeSlot _ _ ⟨r,i⟩⟩)=_
  rw [at_include,at_include];rfl

theorem col_index (a:ℕ) (s:Symbols B groups) (p:Fin B) (g:Fin groups) (r:Tile 0) (i:Fin (((fullSheet a B).tile s 0).cols p g r)):
    ((fullSheet a B).tile s 0).indices p g r i=(colSlots a s p g r i).val.val/2:=rfl

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.row_slot_
#print axioms Paper7.NativeMersenne.col_slot_
