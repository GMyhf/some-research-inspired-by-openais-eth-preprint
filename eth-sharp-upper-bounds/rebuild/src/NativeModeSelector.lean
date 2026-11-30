import NativeModeMetadata
import NativeDescriptorBlockSelector

set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open Endpoint (point)
open RawMenu (Plan Job collect)
open Menu (Base Request selection)
open NativeDescriptorMonomials (segmentPlan emit_selector)

def widths (a : Base) (side : Bool) (rs : List Request) : List (Nat × Nat) :=
  rs.map (fun r=>(opposite side r,(selection a r).width))

def widthPlan (side : Bool) : Plan Base where
  Elem _ := Request
  base := Base.file
  field _ := Request.file
  out a r := pair (point (opposite side r) (selection a r).width) []
  default _ := ⟨0,0,0⟩

theorem width_step (side : Bool) :
    Computes (widthPlan side).raw
      (fun u : Σ a : Base,(widthPlan side).Elem a=>(widthPlan side).out u.1 u.2) := by
  let f := fun u : Σ a : Base,(widthPlan side).Elem a=>(plan side).out u.1 u.2
  let c := copy f
  exact (prints_row side).then_ (c.first.first.both (constant f [])).computes

abbrev Site (side : Bool) := Nat × RawMenu.Job (widthPlan side)

def Site.src {side : Bool} (s : Site side) :=
  pair (tally s.1) s.2.src

def Site.toSelector {side : Bool} (s : Site side) : RawMenu.Job segmentPlan :=
  ⟨s.1,widths s.2.a side s.2.requests⟩

theorem measured_width_tape (side : Bool) :
    Computes (RawMenu.Job.src (p:=widthPlan side))
      (fun u=>RawMenu.frame ((widths u.a side u.requests).map (fun e=>point e.1 e.2))) := by
  have R := collect (widthPlan side) (constant Base.file (Request.file ⟨0,0,0⟩)) (width_step side)
  apply R.congr
  intro u
  unfold RawMenu.Job.out RawMenu.frame SharpUpper.Canonical.serial widths
  rw [List.map_map,List.flatMap_map]
  rfl

/-- Uniform selector from the query and physical degree-request frames.
    No compact widths, prefix lengths, or support mask on the input tape. -/
theorem exact_measured_selector (side : Bool) :
    Computes (Site.src (side:=side))
      (fun s=>s.toSelector.requests.flatMap (NativeDescriptorMonomials.segment s.1)) := by
  let p := copy (Site.src (side:=side))
  have widths' := p.second.computes.then_ ((measured_width_tape side).reindex Prod.snd)
  have input : Computes (Site.src (side:=side)) (RawMenu.Job.src ∘ Site.toSelector) :=
    p.first.computes.both widths'
  exact input.then_ (emit_selector.reindex Site.toSelector)

#print axioms measured_width_tape
#print axioms exact_measured_selector
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



