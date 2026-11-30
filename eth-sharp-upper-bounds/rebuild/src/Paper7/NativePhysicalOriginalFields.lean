import Paper7.NativePhysicalLaneFields
import Paper7.NativePacketPublicData

/-! The selected physical files are precisely the original row and
column banks of the packet oracle, with the same input bit even when
a selected bit is zero. No row permutation is supplied. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels NativePackets NativeTiles SelectedRows NativeMoment NativeOriginalFilteredMoment
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Stream
variable {a B E:ℕ}

def inputBits (e:Locations a B E) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64) (Y X:Fin E→Bool):=
  physicalBits (fromEdges e) (symbols z d) d.val p g (flags e p Y) (flags e p X)

theorem original_fields (l:Lane (Term j)) (U:ℕ) (v:Fin j→ℕ) (m:ℤ→Bool) (C:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (h:Located (l.val v) m C e Y X z p d g) (wide:2^a≤U):
    let P:=fromEdges e;let s:=symbols z d;let L:=P.tile s d.val;let O:=P.order s d.val p g
    let N:=(slots (colMask P s d.val p g)).length;let x:=inputBits e z p d g Y X
    text_ U m C (slotWords l false) v=indexFile (a+1) N (NativeOriginalSourceProduct.columns L p g O) ∧
    text_ U m C (slotBits l false) v=flagFile N (bits L p g O x.2) ∧
    text_ U m C (slotWords l true) v=indexFile (a+1) (L.rows p g) (natFile (fun i=>(P.layout.rowSlot p (L.rowAt p ⟨g,i⟩)).val)) ∧
    text_ U m C (slotBits l true) v=flagFile (L.rows p g) (boolFile x.1):=by
  let P:=fromEdges e;let s:=symbols z d;let L:=P.tile s d.val;let O:=P.order s d.val p g
  let x:=inputBits e z p d g Y X
  let fc:=colMask P s d.val p g;let fr:=rowMask P s d.val p g
  obtain ⟨qw,qb⟩:=lane_fields l false U v m C e Y X z p d g h wide
  obtain ⟨rw_,rb⟩:=lane_fields l true U v m C e Y X z p d g h wide
  change text_ U m C (slotWords l false) v=indexFile (a+1) (slots fc).length (natFile (fun i=>(physical fc i).val)) at qw
  change text_ U m C (slotBits l false) v=flagFile (slots fc).length (boolFile (fun i=>flags e p X (physical fc i))) at qb
  change text_ U m C (slotWords l true) v=indexFile (a+1) (slots fr).length (natFile (fun i=>(physical fr i).val)) at rw_
  dsimp only;refine ⟨qw.trans ?_,qb.trans ?_,rw_.trans ?_,rb⟩
  · exact congrArg (fun f=>indexFile (a+1) (slots fc).length (natFile f)) (funext (fun i=>congrArg Fin.val (col_slot P s d.val p g i).symm))
  · exact congrArg (fun f=>flagFile (slots fc).length (boolFile f)) (funext (fun i=>(selected_bit P s d.val p g (flags e p Y) (flags e p X) i).symm))
  · exact congrArg (fun f=>indexFile (a+1) (slots fr).length (natFile f)) (funext (fun i=>congrArg Fin.val (row_slot P s d.val p g i).symm))

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.original_fields
