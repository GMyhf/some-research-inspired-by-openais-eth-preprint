import NativeDescriptorGroupOrder
import NativeDescriptorGroupRows
import NativeDescriptorSourceRow
import NativeBucketAllIncidence
import TrackGather

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeBucket.Width.Endpoint (point actual_incidence_tape)
open SharpETH.Compact.ActualTrack (limitInput gather gathered)

def groupFrame (a : NativeBucket.Job) (h : Nat) :=
  ({a with h:=h} : NativeBucket.Job).ordered.flatMap
    (fun e=>pair (point e.1 e.2.val) [])

theorem per_bucket : Computes (fun s : NativeBucket.Job × Nat=>pair (groupRaw s.1) (tally s.2))
    (fun s=>groupFrame s.1 s.2) := by
  let raw := fun s : NativeBucket.Job × Nat=>pair (groupRaw s.1) (tally s.2)
  let r := copy raw
  let u := fun s : NativeBucket.Job × Nat=>({s.1 with h:=s.2} : NativeBucket.Job)
  have prep : Prints raw (NativeBucket.Job.raw ∘ u) :=
    (r.first.first.first.both (r.first.first.second.both r.second)).both r.first.second
  exact prep.computes.then_ (actual_incidence_tape.reindex u)

theorem whole_group_tape : Computes groupRaw
    (fun a=>(groupOrdered a).flatMap (fun e=>pair (point e.1 e.2.val) [])) := by
  have run := gather groupRaw (fun a=>a.J-1) groupFrame per_bucket
  let p := copy groupRaw
  let t := p.first.first
  have len : Prints groupRaw (fun a=>tally (a.J-1)) := by
    apply ((t.both (constant groupRaw [true])).then_
      (difference (fun a : NativeBucket.Job=>tally a.J) (fun _=>[true]))).congr
    intro a
    simp [tally]
  apply ((len.both p).computes.then_ run).congr
  intro a
  unfold gathered groupOrdered groupFrame
  rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr a.pos),← List.map_coe_finRange,List.flatMap_map,
    List.flatMap_assoc]
  rfl

def Member.source (a : Member) :=
  pair (groupRaw a.b) (pair (tally a.i.val) a.payload.row.file)

theorem selected_row_source :
    Computes Member.source (fun a=>a.payload.raw) := by
  let p := copy Member.source
  let tape := p.first.computes.then_ (whole_group_tape.reindex Member.b)
  apply ((p.second.first.computes.both tape).both p.second.second.computes).congr
  intro a
  unfold Payload.raw Payload.flagJob NativeBucket.Width.RawMenu.Job.src
    NativeBucket.Width.RawMenu.frame SharpUpper.Canonical.serial Member.payload
    groupPayload selectorPlan
  simp [List.map_map,List.flatMap_map,Function.comp_def]
  rfl

theorem builds_selected_row :
    Computes Member.source
      (fun a=>pair (List.ofFn a.item.flags)
        (NativeTestProjection.Query.mk a.payload.group.length (fun _=>false) a.item).bank) :=
  selected_row_source.then_ measured_group_row

abbrev Relative := Σ a : NativeBucket.Job,Fin a.rowsBlock.set.card

def from_relative (x : Relative) : Member :=
  ⟨x.1,relativeRow x.1 x.2,relative_inside x.1 x.2⟩

def relativeSource (x : Relative) := pair (groupRaw x.1) (tally x.2.val)

theorem relative_payload :
    Computes relativeSource
      (fun x=>pair (List.ofFn (from_relative x).item.flags)
        (NativeTestProjection.Query.mk (from_relative x).payload.group.length
          (fun _=>false) (from_relative x).item).bank) := by
  let p := copy relativeSource
  let bounds := p.first.computes.then_ (group_row_bounds.reindex (fun x : Relative=>x.1))
  let b := copy (fun x : Relative=>pair (tally x.1.rowsBlock.lo) (tally x.1.rowsBlock.hi))
  have l := bounds.then_ b.first.computes
  have i : Computes relativeSource (fun x=>tally (from_relative x).i.val) := by
    apply (l.append p.second.computes).congr
    intro x
    simp only [from_relative,relativeRow,tally,List.replicate_append_replicate]
  let j := fun x : Relative=>NativeDescriptorSourceRow.Job.mk x.1.q (from_relative x).i
  have q : Computes relativeSource (fun x=>(j x).file) :=
    i.both p.first.second.computes
  have row : Computes relativeSource (fun x=>(from_relative x).payload.row.file) :=
    q.then_ (NativeDescriptorSourceRow.measured_row_at.reindex j)
  exact (p.first.computes.both (i.both row)).then_ (builds_selected_row.reindex from_relative)

#print axioms relative_payload
#print axioms selected_row_source
#print axioms builds_selected_row
#print axioms per_bucket
#print axioms whole_group_tape

end SharpETH.Compact.NativeDescriptorMonomials






