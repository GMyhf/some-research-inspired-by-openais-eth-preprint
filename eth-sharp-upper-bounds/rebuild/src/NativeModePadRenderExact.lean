import NativeGraphDim
import TrackGather
import NativeRawLayout
import NativeModePadPorts
import Paper7.NativeGraphOriginalSource

set_option autoImplicit false
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files
open ActualTrack (gather gathered)
open NativeBucket.Width (EdgeGroup record_bytes)

structure TailLayout where
  J : Nat
  P : Nat
  pos : 0<P

def TailLayout.file (a : TailLayout) := pair (tally a.J) (tally a.P)

def TailLayout.edge (a : TailLayout) (r : Fin a.P) : EdgeGroup :=
  ⟨a.J+a.P,Fin.natAdd a.J r,Fin.natAdd a.J r,1⟩

def TailLayout.clip (a : TailLayout) (i : Nat) : Fin a.P :=
  ⟨min i (a.P-1),(min_le_right ..).trans_lt (by have h := a.pos; omega)⟩

theorem clip_live (a : TailLayout) (i : Fin a.P) : a.clip i.val=i := by
  apply Fin.ext
  exact min_eq_left (by have h := i.isLt; omega)

def TailInput := TailLayout × Nat
def tailInput (q : TailInput) := pair q.1.file (tally q.2)

def tailEdge (q : TailInput) := q.1.edge (q.1.clip q.2)

/-- Actual neutral edge record from the same measured old J and pad
block size P. Both endpoints are shifted into the fresh tail, with
the enlarged numeric label width J+P. -/
theorem measured_tail_edge :
    Computes tailInput (fun q=>(tailEdge q).record) := by
  let p := copy tailInput
  have less : Prints tailInput (fun q=>tally (q.1.P-1)) := by
    apply ((p.first.second.both (constant tailInput [true])).then_
      (difference (fun q : TailInput=>tally q.1.P) (fun _=>[true]))).congr
    intro q
    simp [tally]
  let ordinal := ActualPascal.smaller p.second less
  have fresh := (p.first.first.append ordinal).congr (fun q=>by
    change tally q.1.J++tally (min q.2 (q.1.P-1))=tally (q.1.J+(min q.2 (q.1.P-1)))
    exact List.replicate_append_replicate)
  have size := (p.first.first.append p.first.second).congr (fun q=>by
    change tally q.1.J++tally q.1.P=tally (q.1.J+q.1.P)
    exact List.replicate_append_replicate)
  have arg : Prints tailInput (EdgeGroup.src ∘ tailEdge) :=
    size.both (fresh.both (fresh.both (constant tailInput [true])))
  exact arg.computes.then_ (record_bytes.reindex tailEdge)

def TailLayout.rows (a : TailLayout) :=
  (List.finRange a.P).flatMap (fun i=>(a.edge i).record)

/-- A genuine producer of all fresh physical edges. There is no supplied
vertex array; the stream is assembled from measured growing ordinals. -/
theorem actual_fresh_tail_rows : Computes TailLayout.file TailLayout.rows := by
  let p := copy TailLayout.file
  have less : Prints TailLayout.file (fun q=>tally (q.P-1)) := by
    apply ((p.second.both (constant TailLayout.file [true])).then_
      (difference (fun q : TailLayout=>tally q.P) (fun _=>[true]))).congr
    intro q
    simp [tally]
  let go := gather TailLayout.file (fun a=>a.P-1)
    (fun a i=>(tailEdge (a,i)).record) measured_tail_edge
  apply ((less.both p).computes.then_ go).congr
  intro q
  have h : q.P-1+1=q.P := Nat.sub_add_cancel q.pos
  unfold gathered TailLayout.rows
  rw [h,← List.map_coe_finRange,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  change (q.edge (q.clip i.val)).record=(q.edge i).record
  rw [clip_live]

#print axioms clip_live
#print axioms measured_tail_edge
#print axioms actual_fresh_tail_rows
end SharpETH.Compact.NeutralPadding

set_option autoImplicit false
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files
open NativeBucket.Width (Selection actual_envelope EdgeGroup group_bytes)
open NativeBucket.Width.Menu (Base Slot BlockRequest indices)
open NativeBucket.Width.RawMenu (Plan Job collect)

structure WidenedBlock where
  P : Nat
  original : BlockRequest

def WidenedBlock.source (a : WidenedBlock) := pair (tally a.P) a.original.sel.src

def WidenedBlock.edge (a : WidenedBlock) : EdgeGroup :=
  ⟨a.original.a.J+a.P,Fin.castAdd a.P a.original.q.1,
   Fin.castAdd a.P a.original.q.2,a.original.sel.width⟩

/-- Reprint each original block's measured number of records at the
enlarged endpoint bit width. Old slot identities and order are unchanged;
only the two numeric fields are widened, and blank pins stay blank. -/
theorem actual_widened_block :
    Computes WidenedBlock.source (EdgeGroup.bytes ∘ WidenedBlock.edge) := by
  let p := copy WidenedBlock.source
  have width := (p.second.computes.then_
    (actual_envelope.reindex (fun a : WidenedBlock=>a.original.sel))).then_
    (copy (fun a : WidenedBlock=>a.original.sel.out)).first.computes
  have size : Prints WidenedBlock.source (fun a=>tally (a.original.a.J+a.P)) := by
    apply (p.second.second.first.first.append p.first).congr
    intro a
    exact List.replicate_append_replicate
  have req : Computes WidenedBlock.source (EdgeGroup.src ∘ WidenedBlock.edge) :=
    size.computes.both (p.second.second.first.second.first.computes.both
      (p.second.second.first.second.second.computes.both width))
  exact req.then_ (group_bytes.reindex WidenedBlock.edge)

def padOldPlan : Plan (Nat × Base) where
  Elem a := Slot a.2 × Nat
  base a := pair (tally a.1) a.2.file
  field _ r := pair (tally r.1.1.val) (pair (tally r.1.2.val) (tally r.2))
  out a r := (WidenedBlock.mk a.1 ⟨a.2,r.1,r.2⟩).edge.bytes
  default a := ((⟨0,a.2.pos⟩,⟨0,a.2.pos⟩),0)

theorem pad_old_step :
    Computes padOldPlan.raw (fun a : Σ b,padOldPlan.Elem b=>padOldPlan.out a.1 a.2) := by
  let p := copy padOldPlan.raw
  let E := fun a : Σ b,padOldPlan.Elem b=>
    (⟨a.1.1,⟨a.1.2,a.2.1,a.2.2⟩⟩ : WidenedBlock)
  have old : Prints padOldPlan.raw (WidenedBlock.source ∘ E) :=
    p.first.first.both (p.second.second.second.both
      ((p.first.second.first.both (p.second.first.both p.second.second.first)).both
        p.first.second.second))
  exact old.computes.then_ (actual_widened_block.reindex E)

structure PadMode where
  p : Nat
  a : Base
  d : Slot a→Nat

def PadMode.oldPlan (a : PadMode) : Job padOldPlan :=
  ⟨(a.p,a.a),(indices a.a).map (fun q=>(q,a.d q))⟩

/-- Iterate all actual mode request records in their original common
row-major order and output the expanded physical old part. -/
theorem actual_padded_old_rows :
    Computes (Job.src ∘ PadMode.oldPlan) (Job.out ∘ PadMode.oldPlan) :=
  (collect padOldPlan (constant padOldPlan.base (pair [] (pair [] []))) pad_old_step).reindex
    PadMode.oldPlan

#print axioms actual_widened_block
#print axioms pad_old_step
#print axioms actual_padded_old_rows
end SharpETH.Compact.NeutralPadding

set_option autoImplicit false
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files NativeGraphTrial
open NativeBucket.Width (EdgeGroup)
open NativeBucket.Width.Menu (BlockRequest Slot sAt wirePairs left right indices)
open NativeBucket.Width.RawMenu (Job modeJob)

def edgeWord {J : Nat} (g h : Fin J) : List Bool :=
  (EdgeGroup.mk J g h 1).record

def PadMode.tail (a : PadMode) (h : 0<a.p) : TailLayout := ⟨a.a.J,a.p,h⟩

def PadMode.raw (a : PadMode) := pair (tally a.p) (modeJob ⟨a.a,a.d⟩).src

def PadMode.joined (a : PadMode) (h : 0<a.p) :=
  a.oldPlan.out ++ (a.tail h).rows

/-- The exact literal common mode stream and retained padding count
suffice to assemble both pieces in an ordinary measured computation. -/
theorem actual_append_geometry :
    Computes (fun a : {x : PadMode // 0<x.p}=>a.val.raw)
      (fun a=>a.val.joined a.property) := by
  let src := fun a : {x : PadMode // 0<x.p}=>a.val.raw
  let r := copy src
  have first : Prints src (Job.src ∘ fun a : {x : PadMode // 0<x.p}=>a.val.oldPlan) :=
    (r.first.both r.second.first).both r.second.second
  have old := first.computes.then_ (actual_padded_old_rows.reindex Subtype.val)
  let plan := fun a : {x : PadMode // 0<x.p}=>a.val.tail a.property
  have second : Prints src (TailLayout.file ∘ plan) := r.second.first.first.both r.first
  exact old.append (second.computes.then_ (actual_fresh_tail_rows.reindex plan))

def PadMode.widenedRow (a : PadMode) (q : Slot a.a) :=
  edgeWord (Fin.castAdd a.p q.1) (Fin.castAdd a.p q.2)

theorem old_is_resized_original (a : PadMode) :
    a.oldPlan.out=(wirePairs a.a a.d).flatMap a.widenedRow := by
  unfold PadMode.oldPlan Job.out wirePairs
  rw [List.flatMap_map,List.flatMap_assoc]
  apply List.flatMap_congr
  intro q _
  change (List.replicate (sAt a.a a.d q).width (a.widenedRow q)).flatten=
    (List.replicate (sAt a.a a.d q).width q).flatMap a.widenedRow
  simp [List.flatMap,List.map_replicate]

theorem padded_native_exact_bytes (a : PadMode) (h : 0<a.p) :
    rawEdges (appended (left a.a a.d) a.p) (appended (right a.a a.d) a.p)
      (fun _=>false) (fun _=>false) = a.joined h := by
  unfold rawEdges NativePhysicalSlots.File.geometry PadMode.joined
  rw [old_is_resized_original]
  change (List.range ((wirePairs a.a a.d).length+a.p)).flatMap _ = _
  rw [←List.map_coe_finRange,List.flatMap_map]
  unfold List.flatMap
  rw [←List.ofFn_eq_map,List.ofFn_add,List.flatten_append]
  apply congrArg₂ List.append
  · apply congrArg List.flatten
    rw [List.ofFn_eq_map]
    conv_rhs =>
      rw [← List.finRange_map_get (wirePairs a.a a.d),List.map_map]
    apply List.map_congr_left
    intro i _
    have live : i.val < (wirePairs a.a a.d).length+a.p :=
      i.isLt.trans_le (Nat.le_add_right _ _)
    simp [NativePhysicalSlots.File.edgeRow,NativePhysicalSlots.File.edgeIndex,
      NativePhysicalSlots.File.bitAt,PadMode.widenedRow,edgeWord,EdgeGroup.record,
      endpoints,live]
    have idx : (⟨i.val,live⟩ : Fin ((wirePairs a.a a.d).length+a.p)) =
      Fin.castAdd a.p i := Fin.ext rfl
    rw [idx]
    simp [appended,left,right]
  · unfold TailLayout.rows
    change _=(List.finRange a.p).flatMap _
    unfold List.flatMap
    apply congrArg List.flatten
    rw [List.ofFn_eq_map]
    apply List.map_congr_left
    intro i _
    simp [NativePhysicalSlots.File.edgeRow,NativePhysicalSlots.File.edgeIndex,
      NativePhysicalSlots.File.bitAt,PadMode.tail,TailLayout.edge,EdgeGroup.record,
      endpoints,i.isLt]
    have idx : (⟨(wirePairs a.a a.d).length+i.val,Nat.add_lt_add_left i.isLt _⟩ :
        Fin ((wirePairs a.a a.d).length+a.p)) =
      Fin.natAdd (wirePairs a.a a.d).length i := Fin.ext rfl
    rw [idx]
    simp [appended]

#print axioms actual_append_geometry
#print axioms old_is_resized_original
#print axioms padded_native_exact_bytes
end SharpETH.Compact.NeutralPadding
