import Paper7.NativePhysicalSlots
import Paper7.FinitePrecisionSelectedRows

/-! Derive the original tile bijections, symbols, and column order from
occupied physical slots. The same physical wire has the same slot at
the two ends even for arbitrary missing slots and repeated owners. -/
namespace Paper7.NativePhysicalSlots
open NativePackets NativeTiles ModeLabels
variable {a B d groups:ℕ}

structure Sheet (a B:ℕ) where
  present:Fin B→Fin (2^a)→Bool

def Sheet.layout (P:Sheet a B):Layout a B where
  rows:=fun p=>(slots (P.present p)).length
  cols:=fun p=>(slots (P.present p)).length
  rowSlot:=fun p=>physical (P.present p)
  colSlot:=fun p=>physical (P.present p)
  row_inj:=fun p=>physical_inj (P.present p)
  col_inj:=fun p=>physical_inj (P.present p)

def rowTag (s:Symbols B groups) (d:ℕ) (p:Fin B) (j:Fin (2^a)):Fin groups:=s p (!(digit d j.val))
def colTag (s:Symbols B groups) (d:ℕ) (p:Fin B) (j:Fin (2^a)):Fin groups:=s p (digit d j.val)
def residue (d:ℕ) (j:Fin (2^a)):Tile d:=⟨j.val%2^(d+1),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
def rowMask (P:Sheet a B) (s:Symbols B groups) (d:ℕ) (p:Fin B) (g:Fin groups):=mask (P.present p) (rowTag s d p) g
def colMask (P:Sheet a B) (s:Symbols B groups) (d:ℕ) (p:Fin B) (g:Fin groups):=mask (P.present p) (colTag s d p) g
def tileMask (P:Sheet a B) (s:Symbols B groups) (d:ℕ) (p:Fin B) (g:Fin groups) (r:Tile d):=
  mask (colMask P s d p g) (residue d) r

def Sheet.tile (P:Sheet a B) (s:Symbols B groups) (d:ℕ):TileMap P.layout d groups where
  rows:=fun p g=>(slots (rowMask P s d p g)).length
  cols:=fun p g r=>(slots (tileMask P s d p g r)).length
  rowAt:=fun p=>partition (P.present p) (rowTag s d p)
  colAt:=fun p=>(Equiv.sigmaCongrRight (fun g=>partition (colMask P s d p g) (residue d))).trans (partition (P.present p) (colTag s d p))
  indices:=fun p g r=>⟨fun i=>(physical (tileMask P s d p g r) i).val/2^(d+1),by
    intro i j eq;apply physical_inj (tileMask P s d p g r);apply Fin.ext
    have hi:=congrArg Fin.val (masked (colMask P s d p g) (residue d) r i).2
    have hj:=congrArg Fin.val (masked (colMask P s d p g) (residue d) r j).2
    change (physical _ i).val%2^(d+1)=r.val at hi
    change (physical _ j).val%2^(d+1)=r.val at hj
    have v:=Nat.mod_add_div (physical (tileMask P s d p g r) i).val (2^(d+1))
    have w:=Nat.mod_add_div (physical (tileMask P s d p g r) j).val (2^(d+1))
    dsimp only at eq;rw [hi,eq] at v;rw [hj] at w;exact v.symm.trans w⟩
  physical:=by
    intro p g r j
    change (physical (P.present p) (includeSlot (P.present p) (colTag s d p) ⟨g,includeSlot (colMask P s d p g) (residue d) ⟨r,j⟩⟩)).val=_
    rw [at_include];change (physical (colMask P s d p g) (includeSlot _ _ ⟨r,j⟩)).val=_
    rw [at_include];change (physical _ j).val=r.val+2^(d+1)*((physical _ j).val/2^(d+1))
    have h:=congrArg Fin.val (masked (colMask P s d p g) (residue d) r j).2
    exact (Nat.mod_add_div _ _).symm.trans (congrArg (·+_) h)

def Sheet.order (P:Sheet a B) (s:Symbols B groups) (d:ℕ) (p:Fin B) (g:Fin groups):
    Fin (slots (colMask P s d p g)).length≃SelectedRows.Cols (P.tile s d) p g:=
  (partition (colMask P s d p g) (residue d)).symm

theorem row_slot (P:Sheet a B) (s:Symbols B groups) (d:ℕ) (p:Fin B) (g:Fin groups) (i:Fin ((P.tile s d).rows p g)):
    P.layout.rowSlot p ((P.tile s d).rowAt p ⟨g,i⟩)=physical (rowMask P s d p g) i:=at_include ..

theorem col_slot (P:Sheet a B) (s:Symbols B groups) (d:ℕ) (p:Fin B) (g:Fin groups) (i:Fin (slots (colMask P s d p g)).length):
    P.layout.colSlot p ((P.tile s d).colAt p ⟨g,P.order s d p g i⟩)=physical (colMask P s d p g) i:=by
  change physical (P.present p) (includeSlot (P.present p) (colTag s d p) ⟨g,includeSlot _ (residue d) (splitSlot _ (residue d) i)⟩)=_
  rw [include_split,at_include];rfl

theorem Sheet.printed (P:Sheet a B) (s:Symbols B groups) (d:ℕ):Printed (P.tile s d) s:=by
  constructor
  · intro p g i;rw [row_slot];exact (masked (P.present p) (rowTag s d p) g i).2.symm
  · intro p g r j
    let u:=physical (tileMask P s d p g r) j
    have mr:=masked (colMask P s d p g) (residue d) r j
    have cg:P.present p u=true ∧ colTag s d p u=g:=by simpa only [colMask,mask,Bool.and_eq_true,decide_eq_true_eq] using mr.1
    have group:colTag s d p u=g:=cg.2
    have val:=congrArg Fin.val mr.2
    change u.val%2^(d+1)=r.val at val
    exact group.symm.trans (congrArg (s p) (by simp only [digit,val,Nat.mod_eq_of_lt r.isLt]))

end Paper7.NativePhysicalSlots
#print axioms Paper7.NativePhysicalSlots.Sheet.printed
