import NativeDescriptorRightTape
import NativeDescriptorSelector

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeBalancedBlock
open NativeBucket.Width.Endpoint (point)
open NativeBucket.Width.RawMenu (Job frame)
open SharpUpper.Canonical (serial)

theorem right_bounds : Computes rightGroupRaw
    (fun a=>pair (tally a.varsBlock.lo) (tally a.varsBlock.hi)) := by
  let p := copy rightGroupRaw
  exact (p.second.first.both p.first).computes.then_
    (measured_ends.reindex NativeBucket.Job.varsBlock)

theorem right_count : Computes rightGroupRaw (fun a=>tally a.varsBlock.set.card) := by
  let P := fun a : NativeBucket.Job=>pair (tally a.varsBlock.lo) (tally a.varsBlock.hi)
  let p := copy P
  apply (right_bounds.then_ ((p.second.both p.first).then_
    (difference (fun a : NativeBucket.Job=>tally a.varsBlock.hi)
      (fun a=>tally a.varsBlock.lo))).computes).congr
  intro a
  simp [tally,block_size]

abbrev VarSite := Σ a : NativeBucket.Job,Fin a.varsBlock.set.card

def VarSite.file (a : VarSite) := pair (rightGroupRaw a.1) (tally a.2.val)
def VarSite.original (a : VarSite) := a.1.varsBlock.lo+a.2.val

def VarSite.flagJob (a : VarSite) : Job (selectorPlan true) :=
  ⟨a.original,(rightGroupOrdered a.1).map (fun e=>(e.1,e.2.val))⟩
def VarSite.mask (a : VarSite) :=
  (rightGroupOrdered a.1).map (fun e=>decide (e.2.val=a.original))

theorem right_fiber_word : Computes VarSite.file (fun a=>a.mask++[true]) := by
  let p := copy VarSite.file
  let R := fun a : VarSite=>pair (tally a.1.varsBlock.lo) (tally a.1.varsBlock.hi)
  let b := p.first.computes.then_ (right_bounds.reindex (fun a : VarSite=>a.1))
  have lo := b.then_ (copy R).first.computes
  have i : Computes VarSite.file (fun a=>tally a.original) := by
    apply (lo.append p.second.computes).congr
    intro a
    simp [VarSite.original,tally,List.replicate_append_replicate]
  let tape := p.first.computes.then_ (right_group_tape.reindex (fun a : VarSite=>a.1))
  have ready : Computes VarSite.file (fun a=>a.flagJob.src) := by
    apply (i.both tape).congr
    intro a
    simp [VarSite.flagJob,Job.src,NativeBucket.Width.RawMenu.frame,serial,List.map_map,List.flatMap_map,Function.comp_def,selectorPlan]
    rfl
  have masks : Computes VarSite.file VarSite.mask := by
    apply (ready.then_ ((measured_flags true).reindex VarSite.flagJob)).congr
    intro a
    simp [VarSite.flagJob,VarSite.mask,List.map_map,Function.comp_def]
  exact masks.append (constant VarSite.file [true]).computes

#print axioms right_bounds
#print axioms right_count
#print axioms right_fiber_word
end SharpETH.Compact.NativeDescriptorMonomials



