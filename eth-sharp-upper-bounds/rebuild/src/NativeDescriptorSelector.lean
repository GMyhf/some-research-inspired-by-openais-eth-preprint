import NativeRawMenu
import NativeBucketEndpoint

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeBucket.Width.RawMenu (Plan collect)
open NativeBucket.Width.Endpoint (point)

def selectorPlan (right : Bool) : Plan Nat where
  Elem _ := Nat × Nat
  base := tally
  field _ e := point e.1 e.2
  out i e := [decide ((if right then e.2 else e.1)=i)]
  default _ := (0,0)

theorem row_flag (right : Bool) :
    Computes (selectorPlan right).raw
      (fun u : Σ a,(selectorPlan right).Elem a=>(selectorPlan right).out u.1 u.2) := by
  let p := selectorPlan right
  let raw := copy p.raw
  let v := fun u : Σ a,p.Elem a => if right then u.2.2 else u.2.1
  have c : Prints p.raw (fun u=>tally (v u)) := by
    cases right <;> first | exact raw.second.first | exact raw.second.second
  have x := ActualPascal.diff c raw.first
  have y := ActualPascal.diff raw.first c
  have ok := (x.append y)
  apply (ok.ifEmpty (constant p.raw [true]) (constant p.raw [false])).computes.congr
  intro u
  change (if ((tally (v u-u.1))++tally (u.1-v u)).length=0 then [true] else [false]) =
    [decide (v u=u.1)]
  have H : v u-u.1+(u.1-v u)=0 ↔ v u=u.1 := by omega
  simp only [List.length_append,tally,List.length_replicate,H]
  by_cases h:v u=u.1 <;> simp [h]

/-- The same ordered endpoint bytes can drive either side's flag projector.
    This makes no assertion that arbitrary unrelated endpoint lists agree. -/
theorem measured_flags (right : Bool) :
    Computes (NativeBucket.Width.RawMenu.Job.src (p:=selectorPlan right))
      (fun u=>u.requests.map (fun e=>decide ((if right then e.2 else e.1)=u.a))) := by
  have D : Prints (selectorPlan right).base
      (fun a=>(selectorPlan right).field a ((selectorPlan right).default a)) :=
    constant tally (point 0 0)
  apply (collect (selectorPlan right) D (row_flag right)).congr
  intro u
  change (u.requests.flatMap (fun e=>[decide ((if right then e.2 else e.1)=u.a)])) = _
  rw [←List.map_eq_flatMap]

#print axioms row_flag
#print axioms measured_flags
end SharpETH.Compact.NativeDescriptorMonomials