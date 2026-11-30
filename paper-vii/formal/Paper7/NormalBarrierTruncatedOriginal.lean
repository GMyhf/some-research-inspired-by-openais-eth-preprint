import Paper7.NormalBarrierTruncatedExport
import Paper7.NormalBarrierOriginalRequest
import Paper7.NativeDfsOriginalRate

/-! The actual private weighted entry machine provides the complete
coefficient interface of the original variable-ell D1 theorem. All
coefficients are charged, at root precision one in its application. -/
noncomputable section
namespace Paper7.NormalBarrier.TruncatedDirectory
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original PermissionJetRingRegisters
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Source where
  graph : OriginalGraph
  programs : Fin (graph.V+graph.H)→Template graph.s graph.p graph.ell
def Source.directory (a : Source) : Directory:=
  ⟨a.graph.s,a.graph.p,a.graph.ell,a.graph.V+a.graph.H,a.programs⟩
def Source.g (a : Source) : OriginalGraph:={a.graph with descriptor:=a.directory.source}
def Source.problem (a : Source) : Direct.Problem where
  g:=a.g
  entry i bs j:=array (PermissionModulusLift.lifted a.graph.s) (PermissionModulusLift.monic a.graph.s)
    (real_degree a.graph.s) ((a.programs i).job bs).value j 0

def Source.query (a : Source) (i : Fin (a.g.V+a.g.H)) (bs : Word) : Query:=
  ⟨a.directory,i,a.g.width,OriginalRequest.fits a.g i,bs⟩

theorem callback : ∃D : Decider,∃o : Fin D.k,∃A d : ℕ,∀(a : Source) (h : ℕ),
    (∀i,(a.programs i).hidden≤h)→
    let P:=A*(100*(a.g.source.length+1))^d
    a.problem.valid D o ((2^h+1)*P) P := by
  obtain ⟨D,o,A,d,run_⟩:=complete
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
  exact ⟨t,time.trans (Nat.mul_le_mul gas poly),space_mono ret poly⟩

end Paper7.NormalBarrier.TruncatedDirectory
#print axioms Paper7.NormalBarrier.TruncatedDirectory.callback
