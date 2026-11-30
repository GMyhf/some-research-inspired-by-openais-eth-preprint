import Paper7.RegionDemandD1Vertices
import Paper7.NativeDfsGeneratedLeaf
/-! A generated inactive D1 leaf in the regional evaluator. All original
requests descend on the shared stack and every created vertex runs the
archived packet. The only external calls are the original tensor sites. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames Suspend D2Frames

structure Leaves (ops:Fin n→Routine) (entry external:Fin n) where
  mask:Fin n
  product:Fin n
  factor:Fin n
  ordinal_:Fin n
  archive:Fin n
  original:Fin n
  packet:Fin n
  alg:Arithmetic ops entry mask product factor ordinal_
  name_:Emitter Query.source (fun q=>Event.advance (enter archive q.word))
  nameOut:ops ordinal_=name_.routine
  vertices:Vertices ops archive original packet external

theorem Leaves.generated {ops:Fin n→Routine} {i ext:Fin n} (code:Leaves ops i ext) (m:Table ops):
    ∃A e:ℕ,∀(a:History.Leaf) (M W F height:ℕ),let P:=A*(a.r.leaf.source.length+1)^e
    P≤M→P≤W→Entries m.routine ext M W F height a.h→Run m.routine M W
      ((2^a.n.graph.E+1)*((a.traffic+1)*P+784*(a.n.graph.V+a.n.graph.H+1)*F)) (height+3)
      (enter i a.r.leaf.source) a.file:=by
  obtain ⟨B,b,vertex⟩:=code.vertices.uniform m
  obtain ⟨C,c,mask⟩:=code.alg.original m code.name_ code.nameOut
  have poly:PolyBound (fun d=>(d+1)*(B*(d+1)^b+C*(d+1)^c)):=
    (PolyBound.identity.add (PolyBound.constant 1)).mul (by
      repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow)
  obtain ⟨A,e,pay⟩:=poly;refine ⟨A,e,?_⟩;intro a M W F height;dsimp only;intro frame room valid
  let d:=a.r.leaf.source.length;let P:=A*(d+1)^e;let V:=B*(d+1)^b;let H:=C*(d+1)^c
  let R:=a.traffic+1;let N:=a.n.graph.V+a.n.graph.H
  have due:(d+1)*(V+H)≤P:=pay d
  have fits:V+H≤P:=(Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans due
  have bytes:P≤M:=frame;have mem:P≤W:=room
  let tensor:=fun (z:a.vertex) (bs:Word)=>a.φ (a.entry z bs)
  let left:=fun z:Fin a.n.graph.V=>tensor (Fin.castAdd a.n.graph.H z)
  let right:=fun z:Fin a.n.graph.H=>tensor (Fin.natAdd a.n.graph.V z)
  have at_ (σ:a.assignment) (j:a.vertex):Run m.routine M W (R*V+F) (height+1)
      (enter code.archive (Query.mk a.r.geom σ j).word)
      (RingFiles.block a.n.scale a.n.p a.n.ell (rowEntry a.n.graph.x a.n.graph.y left right σ j)):=by
    have raw:=vertex (a.read σ j) M W F height (show V≤M by omega) (show V≤W by omega) valid
    have eq:=combined_port a.r.geom tensor σ j
    change rowEntry a.n.graph.x a.n.graph.y left right σ j=tensor j (a.read σ j).bs at eq
    rw [eq]
    exact raw.weaken (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (a.bound σ j) 1)) _) le_rfl
  have whole:=mask a.r.geom a.n.scale a.n.p a.n.ell left right M W (R*V+F) (height+1)
    (show H≤M by omega) (show H≤W by omega) at_
  have answer:NativeNetwork.contraction (fromPorts a.r.geom.x a.r.geom.y left right)=a.result:=(Direct.map_network a.φ _ _ _ _).symm
  rw [answer] at whole
  have extent:=Bare.source_extent a.r.leaf
  have sites:N≤d:=by change _+_+_+_+N+_≤d at extent;omega
  have vs:(N+1)*(V+H)≤P:=(Nat.mul_le_mul_right _ (Nat.add_le_add_right sites 1)).trans due
  have lifted:=Nat.mul_le_mul_left R vs
  have one:H≤R*H:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have a1:(N+1)*(H+R*V)≤R*P:=by
    calc _≤(N+1)*(R*H+R*V):=Nat.mul_le_mul_left _ (Nat.add_le_add_right one _)
         _=R*((N+1)*(V+H)):=by ring
         _≤_:=lifted
  have a2:(N+1)*F≤784*(N+1)*F:=Nat.mul_le_mul_right F (Nat.le_mul_of_pos_left _ (by decide))
  have finish:(N+1)*(H+(R*V+F))≤R*P+784*(N+1)*F:=by rw [←Nat.add_assoc,Nat.mul_add];exact Nat.add_le_add a1 a2
  exact whole.weaken (Nat.mul_le_mul_left _ finish) le_rfl

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.Leaves.generated
