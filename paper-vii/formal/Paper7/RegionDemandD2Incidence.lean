import Paper7.RegionDemandD2LeafAssembly
import Paper7.RegionDemandFrameLocal
/-! The shared evaluator enumerates actual incident port bits and
reads each original creation directory key. Its leaf output is the
contraction of the two supplied families of local tensors. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D2Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLeaf.OwnerFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames Suspend
open scoped BigOperators

theorem Arithmetic.original {ops:Fin n→Routine} {i j k l v u:Fin n} (q:Arithmetic ops i j k l v) (m:Table ops)
    (prepare:Emitter Query.source (fun q=>Event.advance (enter u q.word))) (selected:ops v=prepare.routine):
    ∃A e:ℕ,∀(g:Geometry) (s w ell:ℕ) (left:Fin g.V→Word→Element s w ell) (right:Fin g.H→Word→Element s w ell)
      (M W F depth:ℕ),let a:=Bare.graphSource g s w ell;let P:=A*(a.source.length+1)^e
      P≤M→P≤W→(∀(σ:Fin g.E→Bool) (z:Fin (g.V+g.H)),Run m.routine M W F depth
        (enter u (Query.mk g σ z).word) (block s w ell (rowEntry g.x g.y left right σ z)))→
      Run m.routine M W ((2^g.E+1)*((g.V+g.H+1)*(P+F))) (depth+2) (enter i a.source)
        (block s w ell (NativeNetwork.contraction (fromPorts g.x g.y left right))):=by
  obtain ⟨B,b,stamp⟩:=local_bound m v prepare selected
  obtain ⟨H,h,base⟩:=q.poly m
  have poly:PolyBound (fun x=>6*(H*(x+1)^h)+B*(7*(x+1))^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,cap⟩:=poly;refine ⟨A,e,?_⟩;intro g s w ell left right M W F depth
  dsimp only;intro frame space_ visit
  let a:=Bare.graphSource g s w ell;let N:=g.V+g.H;let d:=a.source.length
  let L:=leafExtent n d;let Q:=q.work m L;let B₀:=B*(7*(d+1))^b;let H₀:=H*(d+1)^h;let P:=A*(d+1)^e
  have geometry:g.file.length+s+w+ell+N+g.E≤d:=Bare.source_extent a
  have bill:L+Q≤H₀:=base d
  have enough:6*H₀+B₀≤P:=cap d
  have memory:P≤M:=frame;have local_:P≤W:=space_
  let val_:=Bare.row g left right
  have entries (h:ℕ) (_:h<2^a.E) (z:ℕ) (hz:z<a.N):Run m.routine M W (B₀+F) depth
      (enter v (pair (pair g.file (MaskFile.mask g.E h)) (tally z))) (block s w ell (val_ h z)):=by
    let σ:=CircuitBlocks.Boundary.BlockEntry.digits g.E h;let t:Fin (g.V+g.H):=⟨z,hz⟩;let query:Query:=⟨g,σ,t⟩
    have bits:List.ofFn σ=MaskFile.mask g.E h:=(NativeBinary.low_digits ..).symm
    have src:query.source=pair (pair g.file (MaskFile.mask g.E h)) (tally z):=by
      unfold Query.source;rw [show List.ofFn query.σ=MaskFile.mask g.E h from bits]
    have zlt:z<N:=hz
    have short:query.source.length+1≤7*(d+1):=by rw [src];simp only [Product.pair_size,MaskFile.size,tally,List.length_replicate];omega
    have clock:B*(query.source.length+1)^b≤B₀:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left short b)
    have one:=stamp query M W (clock.trans (by omega)) (clock.trans (by omega))
    have reached:=Suspend.advance (one.weaken clock) (visit σ t)
    rw [src] at reached;rw [show val_ h z=rowEntry g.x g.y left right σ t from dif_pos hz]
    exact reached
  have act:=q.bare m a val_ M W (B₀+F) depth (show L≤M by omega) (show Q≤W by omega) entries
  have out:(∑h∈Finset.range (2^a.E),Product.total 1 (val_ h) a.N)=NativeNetwork.contraction (fromPorts g.x g.y left right):=Bare.contraction .. 
  rw [out] at act
  exact act.weaken (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (show 6*Q+(B₀+F)≤P+F by omega))) le_rfl

end Paper7.RegionHierarchy.Deployment.Demand.D2Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Arithmetic.original
