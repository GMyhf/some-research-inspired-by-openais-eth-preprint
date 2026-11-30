import NativeBucketMenu
import NativeGraphDim
import Paper7.NativeGraphOriginalSource

namespace SharpETH.Compact.NativeBucket.Width.Menu
open Paper7 NativeDfsControl.Files
open NativePhysicalSlots.File (edgeRow edgeIndex bitAt geometry)
open NativeGraphTrial (rawEdges endpoints)
open CircuitEncoding.Code (field)

abbrev Slot (a : Base) := Fin a.J × Fin a.J

def indices (a : Base) : List (Slot a) :=
  (List.finRange a.J).product (List.finRange a.J)

def wirePairs (a : Base) (d : Slot a → Nat) : List (Slot a) :=
  (indices a).flatMap (fun q=>List.replicate (sAt a d q).width q)

def Wires (a : Base) (d : Slot a → Nat) := Fin (wirePairs a d).length

def left (a : Base) (d : Slot a → Nat) (i : Wires a d) := ((wirePairs a d).get i).1
def right (a : Base) (d : Slot a → Nat) (i : Wires a d) := ((wirePairs a d).get i).2

def rowWord (a : Base) (q : Slot a) : List Bool :=
  field a.J.size q.1.val ++ (field a.J.size q.2.val ++ [false,false])

def orderedRaw (a : Base) (d : Slot a → Nat) : List Bool :=
  (wirePairs a d).flatMap (rowWord a)

theorem actual_raw_geometry (a : Base) (d : Slot a → Nat) :
    rawEdges (left a d) (right a d) (fun _=>false) (fun _=>false)=orderedRaw a d := by
  unfold rawEdges geometry orderedRaw
  change (List.range (wirePairs a d).length).flatMap _ = _
  rw [←List.map_coe_finRange]
  simp only [List.flatMap_map]
  conv_rhs => rw [←List.finRange_map_get (wirePairs a d),List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp [edgeRow,edgeIndex,bitAt,rowWord,i.isLt]
  rfl

theorem counted_wires (a : Base) (d : Slot a → Nat) :
    (wirePairs a d).length=(indices a |>.map (fun q=>(sAt a d q).width)).sum := by
  unfold wirePairs
  induction indices a with
  | nil => rfl
  | cons q qs ih =>
    simp [List.flatMap_cons,List.length_replicate,ih]

structure BlockRequest where
  a : Base
  q : Slot a
  d : Nat

def BlockRequest.sel (u : BlockRequest) : Selection :=
  selection u.a ⟨u.q.1.val,u.q.2.val,u.d⟩

def BlockRequest.edgeGroup (u : BlockRequest) : EdgeGroup :=
  ⟨u.a.J,u.q.1,u.q.2,u.sel.width⟩

theorem measured_group_raw :
    NativeDfsControl.Files.Computes (Selection.src ∘ BlockRequest.sel)
      (EdgeGroup.bytes ∘ BlockRequest.edgeGroup) := by
  let src := Selection.src ∘ BlockRequest.sel
  let p := copy src
  have width := (actual_envelope.reindex BlockRequest.sel).then_
    (copy (fun a : BlockRequest=>a.sel.out)).first.computes
  have req : Computes src (EdgeGroup.src ∘ BlockRequest.edgeGroup) :=
    p.second.first.first.computes.both (p.second.first.second.first.computes.both
      (p.second.first.second.second.computes.both width))
  exact req.then_ (group_bytes.reindex BlockRequest.edgeGroup)

#print axioms measured_group_raw
#print axioms actual_raw_geometry
#print axioms counted_wires
end SharpETH.Compact.NativeBucket.Width.Menu