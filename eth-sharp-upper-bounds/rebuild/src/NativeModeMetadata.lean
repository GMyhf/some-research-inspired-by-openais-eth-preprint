import NativeBucketEndpoint
import NativeRawMenu
import NativeBucketEnvelope

/-! A mode supplies only its ordered degree requests. Compaction widths,
original counts and the canonical bucket endpoint identities are measured. -/
set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open Endpoint (point)
open RawMenu (Plan Job collect frame)
open Menu (Base Request selection)

def opposite (right : Bool) (r : Request) : Nat := if right then r.g else r.h

def bankRow (a : Base) (s : Bool) (r : Request) : List Bool :=
  let b := selection a r
  pair (point (opposite s r) b.width) (pair (tally b.b.Ngh) (tally r.d))

def plan (side : Bool) : Plan Base where
  Elem _ := Request
  base := Base.file
  field _ := Request.file
  out a r := pair (bankRow a side r) []
  default _ := ⟨0,0,0⟩

theorem prints_row (side : Bool) : Computes (plan side).raw
    (fun u : Σ a : Base,(plan side).Elem a=>(plan side).out u.1 u.2) := by
  let p := copy (plan side).raw
  let sel := fun u : Σ a : Base,(plan side).Elem a=>selection u.1 u.2
  have prep : Prints (plan side).raw (Selection.src ∘ sel) :=
    p.second.second.second.both
      ((p.first.first.both (p.second.first.both p.second.second.first)).both p.first.second)
  let choice := fun u : Σ a : Base,(plan side).Elem a=>tally (opposite side u.2)
  have label : Prints (plan side).raw choice := by
    cases side
    · exact p.second.second.first
    · exact p.second.first
  let fields := fun u : Σ a : Base,(plan side).Elem a=>
    pair (choice u) (sel u).out
  let q := copy fields
  have measured : Computes (plan side).raw fields :=
    label.computes.both (prep.computes.then_ (actual_envelope.reindex sel))
  have trim : Prints fields (fun u=>(plan side).out u.1 u.2) :=
    ((q.first.both q.second.first).both
      (q.second.second.second.second.first.both q.second.second.first)).both
      (constant fields [])
  exact measured.then_ trim.computes

theorem actual_mode_metadata (side : Bool) :
    Computes (RawMenu.Job.src (p:=plan side))
      (fun u=>RawMenu.frame (u.requests.map (bankRow u.a side))) := by
  have run := collect (plan side) (constant Base.file (Request.file ⟨0,0,0⟩)) (prints_row side)
  apply run.congr
  intro u
  unfold RawMenu.Job.out RawMenu.frame SharpUpper.Canonical.serial
  rw [List.flatMap_map]
  rfl

#print axioms prints_row
#print axioms actual_mode_metadata
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



