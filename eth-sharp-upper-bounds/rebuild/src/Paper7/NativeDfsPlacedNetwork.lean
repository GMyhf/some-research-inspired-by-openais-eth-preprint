import Paper7.NativeGraphPhysicalPlacement
import Paper7.FinitePrecisionPersistedPorts
import Paper7.NativeDfsOriginalMenu

/-! The computed placement of the actual edge file gives a packing
and ownership of the original indexed network with its supplied
local tensor values. Rows and columns of the same physical slot
map back to the identical old edge number. -/
noncomputable section
namespace Paper7.NativeDfsNetwork
open NativePhysicalSlots NativePackets NativeNetwork NativeTiles ModeLabels
variable {R:Type} [CommRing R]
  {E V W a P groups d:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin W)
  (A:(v:Fin V)→({e:Fin E // x e=v}→Bool)→R)
  (Z:(w:Fin W)→({e:Fin E // y e=w}→Bool)→R)

def seats (e:Locations a P E) (uniq:Function.Injective e):Fin E≃Row (fromEdges e).layout:=
  Equiv.ofBijective (located e) (NativePhysicalSlots.placement e uniq)
theorem lookup (e:Locations a P E) (uniq:Function.Injective e) (p:Fin P) (i:Fin ((fromEdges e).layout.rows p)):
    e ((seats e uniq).symm ⟨p,i⟩)=(p,(fromEdges e).layout.rowSlot p i):=by
  let q:Row (fromEdges e).layout:=⟨p,i⟩;let j:Fin E:=(seats e uniq).symm q
  have physical_:=same_seat e j
  have at_:located e j=q:=(seats e uniq).apply_symm_apply q
  rw [at_] at physical_;exact physical_.symm

def packing (e:Locations a P E) (uniq:Function.Injective e):Packing (ofTables x y A Z) a P where
  P:=(fromEdges e).layout
  M:=⟨fun _=>Equiv.refl _,fun _ _=>rfl⟩
  rowWire:=(seats e uniq).symm
  colWire:=(seats e uniq).symm
  aligns _ _:=rfl

theorem row_group (e:Locations a P E) (uniq:Function.Injective e) (s:Symbols P groups) (rg:Fin V→Fin groups)
    (aligned:∀j,rowTag s d (e j).1 (e j).2=rg (x j)) (p:Fin P) (g:Fin groups)
    (i:Fin (((fromEdges e).tile s d).rows p g)):
    rg (x ((seats e uniq).symm ⟨p,((fromEdges e).tile s d).rowAt p ⟨g,i⟩⟩))=g:=by
  let sheet:=fromEdges e;let idx:=(sheet.tile s d).rowAt p ⟨g,i⟩
  let j:Fin E:=(seats e uniq).symm ⟨p,idx⟩
  have seat:e j=(p,physical (rowMask sheet s d p g) i):=(lookup e uniq p idx).trans
    (congrArg (fun z=>(p,z)) (row_slot sheet s d p g i))
  have h:=aligned j;rw [seat] at h
  exact h.symm.trans (masked (sheet.present p) (rowTag s d p) g i).2

theorem col_group (e:Locations a P E) (uniq:Function.Injective e) (s:Symbols P groups) (cg:Fin W→Fin groups)
    (aligned:∀j,colTag s d (e j).1 (e j).2=cg (y j)) (p:Fin P) (g:Fin groups) (r:Tile d)
    (i:Fin (((fromEdges e).tile s d).cols p g r)):
    cg (y ((seats e uniq).symm ⟨p,((fromEdges e).tile s d).colAt p ⟨g,r,i⟩⟩))=g:=by
  let sheet:=fromEdges e;let idx:=(sheet.tile s d).colAt p ⟨g,r,i⟩
  let j:Fin E:=(seats e uniq).symm ⟨p,idx⟩
  let t:=(sheet.order s d p g).symm ⟨r,i⟩
  have seat:e j=(p,physical (colMask sheet s d p g) t):=by
    apply (lookup e uniq p idx).trans;apply congrArg (fun z=>(p,z))
    have phys:=col_slot sheet s d p g t
    rw [(sheet.order s d p g).apply_symm_apply] at phys
    exact phys
  have h:=aligned j;rw [seat] at h
  exact h.symm.trans (masked (sheet.present p) (colTag s d p) g t).2

def ownership (e:Locations a P E) (uniq:Function.Injective e) (s:Symbols P groups)
    (rg:Fin V→Fin groups) (cg:Fin W→Fin groups)
    (front:∀j,rowTag s d (e j).1 (e j).2=rg (x j)) (back:∀j,colTag s d (e j).1 (e j).2=cg (y j)):
    Ownership (packing x y A Z e uniq) d groups where
  tiles:=(fromEdges e).tile s d
  rg:=rg
  cg:=cg
  row_in:=row_group x e uniq s rg front
  col_in:=col_group y e uniq s cg back

end Paper7.NativeDfsNetwork
#print axioms Paper7.NativeDfsNetwork.ownership
