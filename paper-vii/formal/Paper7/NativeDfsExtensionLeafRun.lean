import Paper7.NativeDfsExtensionCharge
import Paper7.NativeDfsExtensionSemantics
/-! At a genuine stop the incidence-mask loop calls the archived vertex machine
on the input graph and sums the true products in the selected order. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf.OwnerFile
open NativeDfsLeaf (rowEntry fromPorts)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Stop where
  geo : History.Leaf
  input : Input geo.h.g
  compatible : geo.n.scale=geo.h.g.s
  positive : 0<geo.n.p
abbrev Stop.n (a : Stop) := a.geo.n
abbrev Stop.assignment (a : Stop) := a.geo.assignment
abbrev Stop.vertex (a : Stop) := a.geo.vertex
def Stop.frame (a : Stop) := a.input.frame a.geo.r a.geo.hist a.positive
def Stop.entry (a : Stop) (i : a.vertex) := a.input.value a.n a.geo.hist i
def Stop.φ (a : Stop) := NativeDfsActive.Placed.reduceAt a.input.profile.f a.n.p 1
def Stop.result (a : Stop) := a.input.result a.n a.geo.hist
def Stop.file (a : Stop) := a.input.bytes a.n a.geo.hist
def Stop.read (a : Stop) (σ : a.assignment) (i : a.vertex) : Access :=
  ⟨a.geo.read σ i,a.input,a.compatible,a.positive⟩
theorem generated (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(a:Stop) (T W:ℕ),
    a.input.valid D d T W→let P:=C*(a.frame.job.source.length+1)^e
    ∃u≤(2^a.n.graph.E+1)*((a.geo.traffic+1)*P+784*(a.n.graph.V+a.n.graph.H+1)*T),
      FileCall.Returns Z o (Fields.word a.frame.job.source) (Fields.word a.file) u (P+256*W):=by
  obtain ⟨K,k,A,j,local_⟩:=vertex_uniform D d
  obtain ⟨Z,o,B,b,mask⟩:=Leaf.Bare.original K k
  have fee:PolyBound (fun n=>B*(n+1)^b+1040*(n+1)*(A*(n+1)^j)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pays⟩:=fee
  refine ⟨Z,o,C,e,?_⟩;intro a T W valid
  let n:=a.frame.job.source.length
  let N:=a.n.graph.V+a.n.graph.H
  let H:=A*(n+1)^j;let P:=C*(n+1)^e;let V:=a.geo.traffic+1
  let tensor:=fun (i:a.vertex) (bs:Word)=>a.φ (a.entry i bs)
  let L:=fun v:Fin a.n.graph.V=>tensor (Fin.castAdd a.n.graph.H v)
  let R:=fun v:Fin a.n.graph.H=>tensor (Fin.natAdd a.n.graph.V v)
  have each_ (σ:a.assignment) (i:a.vertex):∃u≤V*H+T,FileCall.Returns K k (Fields.word (Query.mk a.frame.graph σ i).word)
      (Fields.word (Leaf.block a.frame.working (rowEntry a.n.graph.x a.n.graph.y L R σ i))) u (H+W):=by
    obtain ⟨u,hu,go⟩:=local_ (a.read σ i) T W valid
    have eqn:=combined_port a.frame.graph tensor σ i
    change rowEntry a.n.graph.x a.n.graph.y L R σ i=tensor i (a.geo.read σ i).bs at eqn
    rw [eqn]
    exact ⟨u,hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (a.geo.bound σ i) 1)) T),go⟩
  obtain ⟨u,hu,ret⟩:=mask a.frame.graph a.frame.working L R (V*H+T) (H+W) each_
  have eqn:NativeNetwork.contraction (fromPorts a.frame.graph.x a.frame.graph.y L R)=a.result:=(Direct.map_network a.φ _ _ _ _).symm
  rw [eqn] at ret
  have extent:=Leaf.Bare.source_extent a.frame.job
  have small:N≤n:=by change _+_+N+_≤n at extent;omega
  have score:B*(n+1)^b+1040*(n+1)*H≤P:=pays n
  have ht:(N+1)*H≤(n+1)*H:=Nat.mul_le_mul_right _ (Nat.add_le_add_right small 1)
  have hs:H≤(n+1)*H:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have per:B*(n+1)^b+784*(N+1)*H≤P:=by rw [Nat.mul_assoc 1040] at score;rw [Nat.mul_assoc];omega
  have burst:=Nat.mul_le_mul_left V per
  have vc:B*(n+1)^b≤V*(B*(n+1)^b):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have sum:B*(n+1)^b+784*(N+1)*(V*H+T)≤V*P+784*(N+1)*T:=by
    rw [Nat.mul_add,Nat.mul_left_comm (784*(N+1)) V H]
    rw [Nat.mul_add] at burst
    omega
  have work:B*(n+1)^b+256*(H+W)≤P+256*W:=by rw [Nat.mul_assoc 1040] at score;omega
  exact ⟨u,hu.trans (Nat.mul_le_mul_left _ sum),space_mono ret work⟩
end Paper7.NativeDfsExtension
