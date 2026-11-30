import Paper7.AlgebraCoreOrdinaryPlantedCount
import Paper7.AlgebraPermissionCoreTrailer
import Paper7.AlgebraPermissionCoreSigns

/-! Instantiate the actual constructor at the original adaptive pure
arena, with its original N/1000 and N/4000 constants. The arena and
recorded transcript are fixed before the directed core is supplied. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open PermissionSecretTour PermissionPureVertices PermissionSecretSurvivors
open NativeDfsControl NativeDfsControl.Files
open scoped Classical

structure Arena where
  d:ℕ
  copies:ℕ
  frame:PermissionBundleFrame.Frame (CopyCuts.Edge (d+1)) copies
  secret:CycleCompletion.Spanning (Fin (d+1))
  region:Finset (Fin (d+1))
  entry:region
  exit:region
  different:entry≠exit
  large:10000≤d+1
  size:region.card=(d+1)/1000
  pure:∀v∈region,v∉avoided frame secret

namespace Arena
def forbidden (a:Arena):Finset (Arc (Fin (a.d+1))):=prohibited a.frame a.secret
def degreeBound (a:Arena):ℕ:=(a.d+1)/beta
theorem degrees (a:Arena) (v:Fin (a.d+1)) (hv:v∈a.region):degree a.forbidden v≤a.degreeBound:=by
  have h:=(PermissionPureVertices.pure a.secret a.forbidden (compelled a.frame a.secret) v (a.pure v hv)).2
  rw [Fintype.card_fin] at h
  apply (Nat.le_div_iff_mul_le (by decide:0<beta)).mpr
  exact (Nat.mul_comm ..).trans_le h
end Arena

structure CoreInput where
  arena:Arena
  m:ℕ
  arcs:Finset (Arc (Fin m))
  start:Fin m
  finish:Fin m
  distinct:start≠finish
  degree:∀x,degree arcs x≤3
  size:m≤(arena.d+1)/4000

namespace CoreInput
theorem room (p:CoreInput):p.m+2+4*p.arena.degreeBound≤p.arena.region.card:=by
  have a:=p.arena.large
  have b:=p.arena.size
  have c:=p.size
  dsimp only [Arena.degreeBound,beta]
  omega

def directed (p:CoreInput):Directed:=Arcs.input p.arena.forbidden p.arcs p.arena.region
  p.arena.entry.val p.arena.exit.val p.arena.degreeBound p.arena.entry.property
  p.arena.degrees p.degree p.room

theorem remainder_large (p:CoreInput):4*p.arena.degreeBound+1<p.directed.remainder.card:=by
  have rest:=PermissionCoreTrailer.rest_size p.arena.region p.arena.entry.val p.arena.exit.val p.directed.injection
  change p.arena.region.card≤p.directed.remainder.card+(2+Fintype.card (Fin p.m)) at rest
  rw [Fintype.card_fin] at rest
  have a:=p.arena.large
  have b:=p.arena.size
  have c:=p.size
  dsimp only [Arena.degreeBound,beta]
  omega

def plant (p:CoreInput):Plant:=⟨p.directed,p.finish,p.arena.exit.property,p.remainder_large⟩
def source (p:CoreInput):Planted:=⟨p.plant,p.start⟩
def raw (p:CoreInput):Word:=p.source.raw

theorem original:Computes raw (fun p=>p.source.graph.raw):=Planted.original.reindex source

theorem endpoints (p:CoreInput):p.source.first≠p.source.last:=
  fun h=>p.arena.different (Subtype.ext h)

theorem counted (p:CoreInput):
    PermissionCorePhysical.count p.source.predicate p.source.entryVertex p.source.exitVertex=
      PermissionCorePhysical.count (PermissionRepairVertices.banned p.arcs) p.start p.finish:=by
  have h:=p.source.counted p.endpoints
  simpa only [Planted.core,source,plant,directed,Arcs.input,Arcs.graph,decide_eq_true_eq] using h

theorem safe (p:CoreInput) (x y:Fin (p.arena.d+1)) (edge:p.source.graph.edge x y=true):
    x≠y ∧ ¬PermissionRepairVertices.banned p.arena.forbidden x y:=by
  have h:=p.source.safe p.endpoints x y edge
  exact ⟨h.1,of_decide_eq_false h.2⟩

def bits (p:CoreInput):PermissionCoreSigns.Internal p.arena.frame p.arena.region→Bool:=
  PermissionCoreSigns.encode p.arena.frame p.arena.region p.source.predicate

theorem faithful (p:CoreInput) (x y:p.arena.region):
    PermissionCoreSigns.induced p.arena.frame p.arena.region p.bits x y↔p.source.predicate x y:=by
  apply PermissionCoreSigns.encoded p.arena.frame p.arena.secret p.arena.region p.arena.pure
    p.source.predicate ?_ x y
  intro u v edge
  obtain ⟨ne,safe⟩:=p.safe u.val v.val edge
  exact ⟨fun eq=>ne (congrArg Subtype.val eq),safe⟩

theorem original_count (p:CoreInput):
    PermissionCorePhysical.count (PermissionCoreSigns.induced p.arena.frame p.arena.region p.bits)
      p.arena.entry p.arena.exit=
      PermissionCorePhysical.count (PermissionRepairVertices.banned p.arcs) p.start p.finish:=by
  have eq:PermissionCoreSigns.induced p.arena.frame p.arena.region p.bits=p.source.predicate:=
    funext (fun x=>funext (fun y=>propext (p.faithful x y)))
  rw [eq]
  exact p.counted

end CoreInput
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.CoreInput.original
#print axioms Paper7.PermissionCoreOrdinary.CoreInput.original_count
