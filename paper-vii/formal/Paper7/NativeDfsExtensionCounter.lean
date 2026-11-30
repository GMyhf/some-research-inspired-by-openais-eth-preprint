import Paper7.NativeDfsExtensionPhases
/-! A fresh probe opens the same address cursor and concretely constructs
zero at the retained point's nonuniform width. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsActive NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
structure Counter where
  profile : BinaryProfile
  geo : ProbeCounter
  positive : 0<geo.z.sheet 7
def Counter.source := carry Counter.profile (ProbeCounter.source ∘ Counter.geo)
def Counter.use (a : Counter) : Use := ⟨a.profile,a.geo.z.sheet 7,a.positive⟩
def Counter.start (a : Counter) : Files.Word :=
  let z:=a.geo.z
  let c:=NativeDfsBudget.Masked.Runtime.Cursor.Visit.mk z.bank 0
  let v:=Files.pair (Files.pair z.file []) (tally a.geo.j)
  Files.pair v (Files.pair c.source (Files.pair (Leaf.block a.use 0) (Files.pair z.dimensions a.geo.saved)))
def Counter.event (a : Counter) := if a.geo.j<a.geo.z.sheet 8 then goto a.profile .cursor a.start
  else goto a.profile .pointDone a.geo.done_
theorem Counter.action : Prints Counter.source (Event.code ∘ Counter.event) := by
  let src:=(copy Counter.source).second
  let mod_ := (copy Counter.source).first
  let node:=fun a:Counter=>a.geo.z
  let yes:=fun a:Counter=>decide (a.geo.j<a.geo.z.sheet 8)
  have bound:=src.first.then_ ((NodePoint.field 8).reindex node)
  have check_:Prints Counter.source (fun a=>[yes a]):=by
    apply ((src.second.first.both bound).then_ (lessThan _ _)).congr
    intro a;simp only [Function.comp_apply,tally,List.length_replicate];rfl
  have cursor:=src.first.then_ (NodePoint.cursor.reindex node)
  have width:=src.first.then_ ((NodePoint.field 7).reindex node)
  have header:Prints Counter.source (Use.source ∘ Counter.use):=width.both mod_
  have zero:=header.then_ ((Leaf.constant_register false).reindex Counter.use)
  have media:Prints Counter.source (fun a=>a.geo.saved):=
    src.first.both (src.second.first.both (src.second.second.first.both src.second.second.second.second))
  have begun:Prints Counter.source Counter.start:=
    ((src.first.both (constant _ [])).both src.second.first).both
      (cursor.both (zero.both (src.second.second.second.first.both media)))
  have done_:Prints Counter.source (fun a=>a.geo.done_):=(src.first.both src.second.second.first).both src.second.second.second
  apply (choose check_ (advance .cursor (mod_.both begun)) (advance .pointDone (mod_.both done_))).congr
  intro a;by_cases h:a.geo.j<a.geo.z.sheet 8
  · simp only [Function.comp_apply,yes,decide_eq_true h,if_true,Counter.event,if_pos h,goto]
  · simp only [Function.comp_apply,yes,decide_eq_false h,Bool.false_eq_true,if_false,Counter.event,if_neg h,goto]
end Paper7.NativeDfsExtension.Physical
