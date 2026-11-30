import Paper7.NormalBarrierExtensionDirectory
import Paper7.NormalBarrierOriginalRequest
import Paper7.NativeDfsExtensionSemantics

/-! The privately weighted Boolean program directory supplies the
literal original-vertex callback required by the complete-coordinate
DFS theorem. Its time and space follow from the true source file. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionDirectory
open NativeDfsControl NativeDfsControl.Files NativeDfsExtension NativeDfsExtension.Leaf
open NativeDfsActive NativeDfsLeaf.OwnerFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Source where
  graph : OriginalGraph
  field : BinaryProfile
  positive : 0<graph.p
  capacity : 2≤graph.s→PermissionModulusSchedule.degree graph.s≤field.e
  programs : Fin (graph.V+graph.H)→Template ⟨field,graph.p,positive⟩
def Source.directory (a : Source) : Directory:=⟨⟨a.field,a.graph.p,a.positive⟩,a.graph.V+a.graph.H,a.programs⟩
def Source.g (a : Source) : OriginalGraph:={a.graph with descriptor:=a.directory.source}
def Source.input (a : Source) : Input a.g where
  profile:=a.field
  entry i bs:=coords a.field.toProfile ((a.programs i).job bs).value
  capacity:=a.capacity

theorem packed (p : Profile) (w : ℕ) (x : Element p w) : packWord p w (coords p x)=x := by
  apply NativeDfsActive.Placed.array_injective p.f p.monic p.deg
  intro i j
  have iz:i.val=0:=by omega
  change PermissionJetRingRegisters.array p.f p.monic p.deg _ i.val j.val=_
  rw [iz]
  exact pack_coordinates p w (coords p x) j

theorem Source.native (a : Source) (i : Fin (a.g.V+a.g.H)) (bs : Word) :
    a.input.native i bs=((a.programs i).job bs).value:=packed _ _ _

def Source.query (a : Source) (i : Fin (a.g.V+a.g.H)) (bs : Word) : Query:=
  ⟨a.directory,i,a.g.width,OriginalRequest.fits a.g i,bs⟩

theorem callback : ∃D : Decider,∃o : Fin D.k,∃A d : ℕ,∀(a : Source) (h : ℕ),
    (∀i,(a.programs i).hidden≤h)→
    let P:=A*(100*(a.g.source.length+1))^d
    a.input.valid D o ((2^h+1)*P) P := by
  obtain ⟨D,o,A,d,run_⟩:=timed
  refine ⟨D,o,A,d,?_⟩
  intro a h bounded
  dsimp only
  intro σ i
  let bs:=(NativeDfsLeaf.OwnerFile.Query.mk a.g.start.geom σ i).ports
  let q:=a.query i bs
  obtain ⟨t,time,ret⟩:=run_ q
  have short_:q.source.length+1≤100*(a.g.source.length+1):=OriginalRequest.length_ a.g σ i
  have poly:A*(q.source.length+1)^d≤A*(100*(a.g.source.length+1))^d:=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left short_ d)
  have gas:2^(a.programs i).hidden+1≤2^h+1:=Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (bounded i)) 1
  refine ⟨t,time.trans (Nat.mul_le_mul gas poly),?_⟩
  have out:=space_mono ret poly
  change FileCall.Returns D o (Fields.word (a.input.ask i bs))
    (Fields.word (data a.field.toProfile ((a.programs i).job bs).value)) t _ at out
  rw [←a.native i bs] at out
  exact out

end Paper7.NormalBarrier.ExtensionDirectory
#print axioms Paper7.NormalBarrier.ExtensionDirectory.callback
