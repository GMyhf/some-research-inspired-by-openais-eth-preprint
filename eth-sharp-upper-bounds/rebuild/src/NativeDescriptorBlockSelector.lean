import NativeDescriptorSelector

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeBucket.Width.Endpoint (point)
open NativeBucket.Width.RawMenu (Plan Job collect)
open NativeDfsLeaf.MaskFile (choose)

def segment (which : Nat) (site : Nat × Nat) : List Bool :=
  List.replicate site.2 (decide (site.1=which))

def segmentPlan : Plan Nat where
  Elem _ := Nat × Nat
  base := tally
  field _ p := point p.1 p.2
  out := segment
  default _ := (0,0)

theorem emit_segment : Computes segmentPlan.raw
    (fun a : Σ n,segmentPlan.Elem n=>segmentPlan.out a.1 a.2) := by
  let src := segmentPlan.raw
  let q := copy src
  have check := (row_flag false).reindex
    (fun a : Σ n,segmentPlan.Elem n=>(⟨a.1,a.2⟩ : Σ n,(selectorPlan false).Elem n))
  let w := fun a : Σ n,segmentPlan.Elem n=>tally a.2.2
  let raw : Prints src w := q.second.second
  have no_ : Prints src (fun a=>List.replicate a.2.2 false) := by
    apply (raw.then_ (substitute w (fun _=>[false]))).congr
    intro a
    rw [← List.map_eq_flatMap,List.map_const']
    simp [w,tally]
  let flag := fun (a : Σ n,segmentPlan.Elem n)=>decide (a.2.1=a.1)
  let tag := fun a=>[flag a]
  let box := fun a=>pair (tag a) (pair (w a) (List.replicate a.2.2 false))
  let b := copy box
  have tagged : Computes src tag := check
  have shaped : Computes src box := tagged.both (raw.both no_).computes
  have f : Prints box (fun a=>[flag a]) := b.first
  apply (shaped.then_
    (choose f b.second.first b.second.second).computes).congr
  intro a
  change (if decide (a.2.1=a.1) then w a else List.replicate a.2.2 false) = segment a.1 a.2
  by_cases h:a.2.1=a.1 <;> simp [h,w,segment,tally]

/-- A selector marks exactly one measured block, including the zero-width
case. The indexed widths are the incoming byte fields, not supplied prefix
sums or unverified support masks; authentic measured widths bind upstream. -/
theorem emit_selector : Computes (Job.src (p:=segmentPlan))
    (fun a=>a.requests.flatMap (segment a.a)) :=
  collect segmentPlan (constant tally (point 0 0)) emit_segment

#print axioms emit_segment
#print axioms emit_selector
end SharpETH.Compact.NativeDescriptorMonomials

