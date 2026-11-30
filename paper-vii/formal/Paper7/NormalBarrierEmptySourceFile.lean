import Paper7.NormalBarrierOwnedEmptyGraph
import Paper7.NormalBarrierSparseFullRecovery

/-! An ordinary file printer gives zero-edge inputs the harmless
positive scheduling bounds. No site, private bit or owner is removed,
and the full sparse algorithm still returns the original witness words. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeValueOracle
open WordClass.Physical CircuitLanguages CircuitLanguages.Preparation
attribute [local irreducible] Prints Computes

theorem Source.unit_file : Prints Source.raw (fun a=>a.unitHost.raw) := by
  have graph:Prints Source.raw (fun a=>a.base.source):=(copy Source.raw).first
  have n0:Num Source.raw (fun a=>a.graph.E):=graph.then_ ((OriginalGraph.field 0).reindex Source.base)
  have n1:Num Source.raw (fun a=>a.graph.V):=graph.then_ ((OriginalGraph.field 1).reindex Source.base)
  have n2:Num Source.raw (fun a=>a.graph.H):=graph.then_ ((OriginalGraph.field 2).reindex Source.base)
  have old:Num Source.raw (fun a=>a.graph.s):=graph.then_ ((OriginalGraph.field 3).reindex Source.base)
  have one:Num Source.raw (fun _=>1):=constant _ (tally 1)
  have test:Flag Source.raw (fun a=>decide (a.graph.s<1)):=
    Capped.totalize (MainUniform.Numbers.lt_ old.computes one.computes)
  have n3:Num Source.raw (fun a=>max 1 a.graph.s):=by
    apply (NativeDfsLeaf.MaskFile.choose test one old).congr
    intro a
    by_cases small:a.graph.s<1
    · have zero:a.graph.s=0:=by omega
      simp [zero]
    · simp only [decide_eq_false small,Bool.false_eq_true,if_false,Nat.max_eq_right (by omega : 1≤a.graph.s)]
  let fields (a:Source):Fin 7→ℕ:=![a.graph.E,a.graph.V,a.graph.H,max 1 a.graph.s,1,1,1]
  have nums (i:Fin 7):Num Source.raw (fun a=>fields a i):=by
    fin_cases i
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact one
    · exact one
    · exact one
  exact ((tuple_written Source.raw fields nums).both
    (graph.second.first.both (constant _ []))).both (copy Source.raw).second

end Paper7.NormalBarrier.ExtensionNetwork
namespace Paper7.NormalBarrier.Isolation.EmptySparse
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ExtensionNetwork OwnedLocals
attribute [local irreducible] Prints Computes

structure Input where
  host:Source
  empty:host.graph.E=0
  sparsity:ℕ
  hidden:ℕ
  privateBound:∀i,host.hidden i≤hidden
def Input.source (a:Input):Word:=pair a.host.raw (tally a.sparsity)
def Input.normalized (a:Input):SparseFirstPass.Input 1:=
  ⟨a.host.unitHost,a.sparsity,a.hidden,a.privateBound,a.host.edgeless a.empty⟩
def Input.answer (a:Input):=SparseRecovery.answer a.normalized
def Input.gas (K:ℕ) (a:Input):=a.normalized.gas K

theorem prepared:Prints Input.source (SparseFirstPass.Input.source ∘ Input.normalized):=
  ((copy Input.source).first.then_ (Source.unit_file.reindex Input.host)).both (copy Input.source).second

theorem ordinary:∃K,DensePacketRing.Timed Input.source Input.answer (Input.gas K):=by
  obtain ⟨K,run_⟩:=SparseRecovery.ordinary 1
  exact ⟨K,DensePacketRing.Timed.pre prepared (run_.reindex Input.normalized)
    (fun a=>Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K _ _))⟩

theorem original (a:Input) (W:Finset (Witness a.host.width)) (size:W.card≤a.sparsity)
    (odd:∀A∈W,Odd (extensions a.host.model A).card) (no:∀A∉W,(extensions a.host.model A).card=0):
    (SparseRecovery.decoder a.normalized).count=W.card ∧
    (SparseRecovery.decoder a.normalized).answers.toFinset=W.image DecodeFile.serialized ∧
    (SparseRecovery.decoder a.normalized).answers.Nodup ∧
    (SparseRecovery.decoder a.normalized).answers.length=W.card :=
  SparseRecovery.correct a.normalized W size odd no

end Paper7.NormalBarrier.Isolation.EmptySparse
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Source.unit_file
#print axioms Paper7.NormalBarrier.Isolation.EmptySparse.ordinary
#print axioms Paper7.NormalBarrier.Isolation.EmptySparse.original
