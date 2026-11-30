import Paper7.NativeDfsRootQueryCost
import Paper7.NativeDfsScalarReturn
/-! Direct contraction at the original root. The leaf routine sees
only the original raw descriptor, combined vertex field and its
source-order incident spins, and returns the original coefficient
word. Both root initialization and archive lookups are charged. -/
noncomputable section
namespace Paper7.NativeDfsActive.Direct
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsLeaf.RingFiles
open PermissionCoordinateInput PermissionModulusSchedule PermissionJetRingRegisters NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Problem where
  g:OriginalGraph
  entry:(v:Fin (g.V+g.H))→List Bool→ℕ→FinitePrecision.Word g.p

abbrev Problem.geom (h:Problem):=h.g.start.geom
def Problem.local_ (h:Problem) (i:Fin (h.g.V+h.g.H)) (bits:Word):Element h.g.s h.g.p h.g.ell:=
  RootWord.lift (PermissionModulusLift.lifted h.g.s) h.g.p h.g.ell (h.entry i bits)
def Problem.l (h:Problem) (v:Fin h.g.V):=h.local_ (Fin.castAdd h.g.H v)
def Problem.r (h:Problem) (v:Fin h.g.H):=h.local_ (Fin.natAdd h.g.V v)
def Problem.claim (h:Problem):=NativeNetwork.contraction (fromPorts h.g.x h.g.y h.l h.r)
def Problem.out (h:Problem):Word:=block h.g.s h.g.p h.g.ell h.claim
def Problem.ask (h:Problem) (i:Fin (h.g.V+h.g.H)) (bits:Word):Word:=
  Files.pair h.g.descriptor (Files.pair (CircuitEncoding.Code.field h.g.width i.val) bits)
def Problem.valid (h:Problem) (D:Decider) (d:Fin D.k) (T W:ℕ):Prop:=
  ∀(σ:Fin h.g.E→Bool) (i:Fin (h.g.V+h.g.H)),let bits:=(Query.mk h.geom σ i).ports
    ∃t≤T,FileCall.Returns D d (Fields.word (h.ask i bits)) (Fields.word (words h.g.p h.g.ell (h.entry i bits))) t W

def Problem.visit (h:Problem) (σ:Fin h.g.E→Bool) (v:Fin (h.g.V+h.g.H)):RootVisit:=
  ⟨h.g,σ,v,h.entry v (Query.mk h.geom σ v).ports⟩

theorem Problem.at_ (h:Problem) (σ:Fin h.g.E→Bool) (v:Fin (h.g.V+h.g.H)):
    rowEntry h.g.x h.g.y h.l h.r σ v=RootWord.lift (PermissionModulusLift.lifted h.g.s) h.g.p h.g.ell (h.visit σ v).coefficients:=
  combined_port h.geom h.local_ σ v

theorem Problem.report (h:Problem):block h.g.s h.g.p h.g.ell (NativeNetwork.contraction (fromPorts h.geom.x h.geom.y h.l h.r))=h.out:=rfl

attribute [local irreducible] PermissionModulusLift.lifted Problem.claim

theorem rooted (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(h:Problem) (T W:ℕ),
    h.valid D d T W→let P:=C*(h.g.start.leaf.source.length+1)^e
    ∃t≤(2^h.g.E+1)*(P+784*(h.g.V+h.g.H+1)*T),FileCall.Returns Z o (Fields.word h.g.start.leaf.source)
      (Fields.word h.out) t (P+256*W):=by
  obtain ⟨L,l,A,a,entry⟩:=RootVisit.uniform D d
  obtain ⟨Z,o,B,b,masks⟩:=Bare.original L l
  have fee:PolyBound (fun n=>B*(n+1)^b+1040*(n+1)*(A*(n+1)^a)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩;intro h T W ok
  let n:=h.g.start.leaf.source.length;let H:=A*(n+1)^a;let N:=h.g.V+h.g.H;let P:=C*(n+1)^e
  have leaf (σ:Fin h.g.E→Bool) (i:Fin (h.g.V+h.g.H)):∃t≤H+T,FileCall.Returns L l
      (Fields.word (Query.mk h.geom σ i).word) (Fields.word (block h.g.s h.g.p h.g.ell (rowEntry h.g.x h.g.y h.l h.r σ i))) t (H+W):=by
    let v:=h.visit σ i
    obtain ⟨t,ht,z⟩:=ok σ i
    obtain ⟨u,hu,ans⟩:=entry v t W z
    rw [h.at_];exact ⟨u,hu.trans (Nat.add_le_add_left ht _),ans⟩
  obtain ⟨t,ht,ret⟩:=masks h.geom h.g.s h.g.p h.g.ell h.l h.r (H+T) (H+W) leaf
  rw [h.report] at ret
  have sz:=Bare.source_extent h.g.start.leaf
  have nn:N≤n:=by change _+_+_+_+N+_≤n at sz;omega
  have score:B*(n+1)^b+1040*(n+1)*H≤P:=pay n
  have times:(N+1)*H≤(n+1)*H:=Nat.mul_le_mul_right _ (Nat.add_le_add_right nn 1)
  have pos:H≤(n+1)*H:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have cost:B*(n+1)^b+784*(N+1)*(H+T)≤P+784*(N+1)*T:=by
    rw [Nat.mul_add,Nat.mul_assoc 784 (N+1) H];rw [Nat.mul_assoc 1040] at score;omega
  have work:B*(n+1)^b+256*(H+W)≤P+256*W:=by rw [Nat.mul_assoc 1040] at score;omega
  exact ⟨t,ht.trans (Nat.mul_le_mul_left _ cost),space_mono ret work⟩
end Paper7.NativeDfsActive.Direct
#print axioms Paper7.NativeDfsActive.Direct.rooted
