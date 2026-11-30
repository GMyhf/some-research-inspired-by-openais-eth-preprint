import Paper7.NativeDfsVertexCharge
import Paper7.NativeDfsArchiveRecurrence
/-! The numerical leaf case has no external packet-entry hypothesis.
It reads every actual inherited birth designation, runs the one
fixed vertex device, performs the complete spin sum and returns the
reduction of the original integral tensor contraction. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

structure Leaf where
  h:Direct.Problem
  r:Rooted
  hist:Trace h.g r.node
  ok:Consistent h.g r.node hist

abbrev Leaf.n (a:Leaf):=a.r.node
abbrev Leaf.vertex (a:Leaf):=Fin (a.n.graph.V+a.n.graph.H)
abbrev Leaf.assignment (a:Leaf):=Fin a.n.graph.E→Bool
def Leaf.read (a:Leaf) (σ:a.assignment) (v:a.vertex):Read:=⟨a.h,a.r,a.hist,a.ok,σ,v⟩
def Leaf.entry (a:Leaf) (i:a.vertex):Word→Integral a.n.scale a.n.ell:=value a.h a.n a.hist a.ok i
def Leaf.network (a:Leaf):NativeNetwork.Net (Integral a.n.scale a.n.ell):=fromPorts a.n.graph.x a.n.graph.y
  (fun v=>a.entry (Fin.castAdd a.n.graph.H v)) (fun v=>a.entry (Fin.natAdd a.n.graph.V v))
def Leaf.φ (a:Leaf):=Placed.reduceAt (PermissionModulusLift.lifted a.n.scale) a.n.p a.n.ell
def Leaf.result (a:Leaf):=a.φ (NativeNetwork.contraction a.network)
def Leaf.file (a:Leaf):=block a.n.scale a.n.p a.n.ell a.result

def Leaf.traffic (a:Leaf):ℕ:=Finset.univ.sup (fun σ:a.assignment=>Finset.univ.sup (fun i:a.vertex=>(a.read σ i).traffic))
theorem Leaf.bound (a:Leaf) (σ:a.assignment) (v:a.vertex):(a.read σ v).traffic≤a.traffic:=
  (Finset.le_sup (f:=fun i:a.vertex=>(a.read σ i).traffic) (Finset.mem_univ v)).trans
    (Finset.le_sup (f:=fun s:a.assignment=>Finset.univ.sup (fun i:a.vertex=>(a.read s i).traffic)) (Finset.mem_univ σ))

theorem generated (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(a:Leaf) (T W:ℕ),
    a.h.valid D d T W→let P:=C*(a.r.leaf.source.length+1)^e
    ∃u≤(2^a.n.graph.E+1)*((a.traffic+1)*P+784*(a.n.graph.V+a.n.graph.H+1)*T),
      FileCall.Returns Z o (Fields.word a.r.leaf.source) (Fields.word a.file) u (P+256*W):=by
  obtain ⟨K,k,A,j,local_⟩:=vertex_uniform D d
  obtain ⟨Z,o,B,b,mask⟩:=Bare.original K k
  have fee:PolyBound (fun n=>B*(n+1)^b+1040*(n+1)*(A*(n+1)^j)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pays⟩:=fee
  refine ⟨Z,o,C,e,?_⟩;intro a T W valid
  let n:=a.r.leaf.source.length
  let N:=a.n.graph.V+a.n.graph.H
  let H:=A*(n+1)^j;let P:=C*(n+1)^e;let V:=a.traffic+1
  let tensor:=fun (i:a.vertex) (bs:Word)=>a.φ (a.entry i bs)
  let L:=fun v:Fin a.n.graph.V=>tensor (Fin.castAdd a.n.graph.H v)
  let R:=fun v:Fin a.n.graph.H=>tensor (Fin.natAdd a.n.graph.V v)
  have each_ (σ:a.assignment) (i:a.vertex):∃u≤V*H+T,FileCall.Returns K k (Fields.word (Query.mk a.r.geom σ i).word)
      (Fields.word (block a.n.scale a.n.p a.n.ell (rowEntry a.n.graph.x a.n.graph.y L R σ i))) u (H+W):=by
    obtain ⟨u,hu,go⟩:=local_ (a.read σ i) T W valid
    have eqn:=combined_port a.r.geom tensor σ i
    change rowEntry a.n.graph.x a.n.graph.y L R σ i=tensor i (a.read σ i).bs at eqn
    rw [eqn]
    exact ⟨u,hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (a.bound σ i) 1)) T),go⟩
  obtain ⟨u,hu,ret⟩:=mask a.r.geom a.n.scale a.n.p a.n.ell L R (V*H+T) (H+W) each_
  have eqn:NativeNetwork.contraction (fromPorts a.r.geom.x a.r.geom.y L R)=a.result:=(Direct.map_network a.φ _ _ _ _).symm
  rw [eqn] at ret
  have extent:=Bare.source_extent a.r.leaf
  have small:N≤n:=by change _+_+_+_+N+_≤n at extent;omega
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
end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.generated
