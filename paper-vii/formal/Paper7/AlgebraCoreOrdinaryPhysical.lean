import Paper7.AlgebraCoreOrdinaryOriginalArena
import Paper7.AlgebraCoreOrdinarySubcube

/-! One ordinary polynomial encoder prints the original positive
permission file for the fully constructed core and trailer. The fixed
subcube is represented by its baseline sign bank and selected-copy
bitmap, both independent of the supplied core. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset CopyCuts PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files
open scoped Classical BigOperators

structure PhysicalJob where
  input:CoreInput
  root:Fin (input.arena.d+1)
  baseline:Port (input.arena.d+1) input.arena.copies→Bool
  selected:Port (input.arena.d+1) input.arena.copies→Bool

namespace PhysicalJob
def base (p:PhysicalJob):PermissionFile:=⟨p.input.arena.d,p.input.arena.copies,p.root,p.baseline⟩
def writer (p:PhysicalJob):PermissionWriter:=⟨p.base,p.selected,p.input.source.graph.edge⟩
def raw (p:PhysicalJob):Word:=pair p.input.raw (pair p.base.raw (table p.writer.mask))
def result (p:PhysicalJob):PermissionFile:=p.writer.result

theorem writer_file:Computes raw (fun p=>p.writer.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have graph:=src.first.then_ (CoreInput.original.reindex PhysicalJob.input)
  exact src.second.first.both (src.second.second.both graph)

theorem original:Computes raw (fun p=>p.result.raw):=
  writer_file.then_ (PermissionWriter.original.reindex writer)

variable {I O:Type} [Fintype I] (p:CoreInput)
  (P:PermissionProbeTranscript.Program (Edge (p.arena.d+1)) p.arena.copies O) (o:O)
  (root:Fin (p.arena.d+1))
  (f:PermissionCoreFamily.Family (I:=I) P (p.arena.frame,o) root p.arena.region p.arena.entry p.arena.exit)

def family (sig:I→Bool→Bool):PhysicalJob:=
  ⟨p,root,f.input sig (fun _=>false),Subcube.selected f⟩

theorem signs (ends:∀e:PermissionCoreSigns.Internal p.arena.frame p.arena.region,(f.pins (.inr e)).1=e.val)
    (sig:I→Bool→Bool):
    (family p P o root f sig).result.signs=f.input sig p.bits:=by
  have same:Subcube.bits (hist:=(p.arena.frame,o)) (R:=p.arena.region) p.source.graph.edge=p.bits:=by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Subcube.bits,CoreInput.bits,PermissionCoreSigns.encode,
      decide_eq_true_eq,Planted.predicate]
  rw [←same]
  exact funext (Subcube.same f ends sig p.source.graph.edge)

theorem counted (ends:∀e:PermissionCoreSigns.Internal p.arena.frame p.arena.region,(f.pins (.inr e)).1=e.val)
    (sig:I→Bool→Bool):
    countCNF root (family p P o root f sig).result.signs=
      PermissionCorePhysical.count (PermissionRepairVertices.banned p.arcs) p.start p.finish *
        ∏i,((sig i false).toNat+(sig i true).toNat):=by
  rw [signs p P o root f ends sig,f.models,p.original_count]

theorem transcript (ends:∀e:PermissionCoreSigns.Internal p.arena.frame p.arena.region,(f.pins (.inr e)).1=e.val)
    (sig:I→Bool→Bool):
    PermissionProbeTranscript.inspect P PermissionBundleFrame.blank (family p P o root f sig).result.signs=
      (p.arena.frame,o):=by
  rw [signs p P o root f ends sig]
  exact f.branch sig p.bits

end PhysicalJob
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.PhysicalJob.original
#print axioms Paper7.PermissionCoreOrdinary.PhysicalJob.counted
#print axioms Paper7.PermissionCoreOrdinary.PhysicalJob.transcript
