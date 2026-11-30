import NativeRawMenu

namespace SharpETH.Compact.NativeBucket.Width.RawMenu
open Paper7 NativeDfsControl.Files ReductionLanguages
open Menu (Base Slot BlockRequest wirePairs indices rowWord orderedRaw)
open NativeGraphTrial (rawEdges)

def item (a : Base) (r : Slot a × Nat) := BlockRequest.mk a r.1 r.2

def plan : Plan Base where
  Elem a := Slot a × Nat
  base := Base.file
  field _ r := pair (tally r.1.1.val) (pair (tally r.1.2.val) (tally r.2))
  out a r := (item a r).edgeGroup.bytes
  default a := ((⟨0,a.pos⟩,⟨0,a.pos⟩),0)

theorem plan_call : Computes plan.raw (fun s : Σ a, plan.Elem a=>plan.out s.1 s.2) := by
  let p := copy plan.raw
  let U := fun s : Σ a, plan.Elem a=>item s.1 s.2
  have prep : Prints plan.raw (fun s=>(U s).sel.src) :=
    p.second.second.second.both
      ((p.first.first.both (p.second.first.both p.second.second.first)).both p.first.second)
  exact prep.computes.then_ (Menu.measured_group_raw.reindex U)

def Mode := Σ a : Base, Slot a → Nat

def modeJob (m : Mode) : Job plan :=
  ⟨m.1,(indices m.1).map (fun i=>(i,m.2 i))⟩

theorem all_byte_geometry : Computes (Job.src ∘ modeJob)
    (fun m=>rawEdges (Menu.left m.1 m.2) (Menu.right m.1 m.2) (fun _=>false) (fun _=>false)) := by
  have run := collect plan (constant Base.file (pair [] (pair [] []))) plan_call
  apply (run.reindex modeJob).congr
  intro m
  rw [Menu.actual_raw_geometry]
  change ((indices m.1).map (fun i=>(i,m.2 i))).flatMap _ = _
  unfold orderedRaw wirePairs
  rw [List.flatMap_map,List.flatMap_assoc]
  apply List.flatMap_congr
  intro r hr
  have eq (k : Nat) :
      ((List.replicate k r).flatMap (rowWord m.1))=(List.replicate k (rowWord m.1 r)).flatten := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ,List.flatMap_cons,List.flatten_cons,ih]
  exact (eq _).symm

#print axioms plan_call
#print axioms all_byte_geometry
end SharpETH.Compact.NativeBucket.Width.RawMenu