import Paper7.NormalBarrierBinaryPathScalar
import Paper7.NormalBarrierBinaryPathPriorPorts
import Paper7.NormalBarrierTruncatedExport

/-! Run the inherited acceptance circuit on every genuine private mask in a
readdressed old row. Truncation and root precision are both one, so the sole
exported bit is the old row parity. Only this inherited private sum has the
explicit exponential multiplier. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.PriorPorts
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeDfsLeaf.RingFiles NativeValueOracle
open NativeDfsLagrange.Original PermissionJetRingRegisters MainReconstruction
open ExtensionNetwork Fingerprint Geometry WordClass.Physical QuadraticVerifier
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open scoped BigOperators
attribute [local irreducible] Prints Computes
def Query.template_ (a:Query):TruncatedDirectory.Template 3 1 1 where
  ports:=ports a.p.a.graph a.v
  hidden:=a.p.a.hidden a.v
  factors:=1
  atoms:=fun _=>⟨a.p.a.accept a.v,0,1⟩
def Query.machine (a:Query):TruncatedDirectory.Query where
  directory:=⟨3,1,1,1,fun _=>a.template_⟩
  index:=0
  width:=0
  fits:=by change (0:ℕ)<1;decide
  bits:=portWord a.p.a.graph a.v a.ps
def Query.parity (a:Query):StatePath.Bit:=BinaryPath.parity a.p.a.model a.v a.ps
def scalar:StatePath.Bit→+*Element 3 1 1:=(RootWord.embedding (PermissionModulusLift.lifted 3) 1 1).comp Scalar.jet
theorem scalar_read (z:StatePath.Bit):array (PermissionModulusLift.lifted 3) (PermissionModulusLift.monic 3) (real_degree 3) (scalar z) 0 0=z:=
  (RootWord.read_base _ _ (real_degree 3) 1 1 (Scalar.jet z) 0).trans (Scalar.read z)

theorem Query.machine_value (a:Query):a.machine.job.value=scalar a.parity:=by
  rw [Query.parity,BinaryPath.parity,map_sum]
  change (∑h:Fin (a.p.a.hidden a.v)→Bool,∏j:Fin 1,a.machine.job.term h j)=_
  apply Finset.sum_congr rfl;intro h _
  rw [Fin.prod_univ_one]
  change (if a.p.a.model.table a.v a.ps h then (1:Element 3 1 1) else 0)=
    scalar (if a.p.a.model.table a.v a.ps h then 1 else 0)
  cases a.p.a.model.table a.v a.ps h <;>simp
theorem Query.reply (a:Query):a.machine.answer=[RankReduction.Tape.bit a.parity]:=by
  have coord:a.machine.arr 0 0=a.parity:=
    (congrArg (fun e:Element 3 1 1=>array (PermissionModulusLift.lifted 3) (PermissionModulusLift.monic 3) (real_degree 3) e 0 0) a.machine_value).trans (scalar_read a.parity)
  change NativeBinary.encode 1 (a.machine.arr 0 0)++[]=[RankReduction.Tape.bit a.parity]
  rw [coord,List.append_nil,Scalar.encoded]
theorem row_program:Prints Query.raw (TruncatedDirectory.Query.source ∘ Query.machine):=by
  have header:Prints Query.raw (fun a=>OwnedTemplateFiles.table (OwnedTemplateFiles.Site.file ∘ a.p.a.site)):=
    root_.first.second.first
  have i:Num Query.raw (fun a=>a.v.val):=(copy Query.raw).second.first
  have chosen:=OwnedTemplateFiles.select (fun a:Query=>OwnedTemplateFiles.Site.file ∘ a.p.a.site) header Query.v i
  let src:=Query.raw
  have atom:=chosen.second.second.both (constant src (Files.pair (block 3 1 1 0) (block 3 1 1 1)))
  have bank:=chosen.first.both (chosen.second.first.both ((constant src (tally 1)).both (atom.both (constant src []))))
  have dir:=(constant src (Files.pair (tally 3) (Files.pair (tally 1) (tally 1)))).both (bank.both (constant src []))
  apply (dir.both ((constant src []).both ordinary)).congr;intro a
  simp [TruncatedDirectory.Query.source,EntryDirectory.Query.source,TruncatedDirectory.Query.file,
    Query.machine,TruncatedDirectory.Directory.file,EntryDirectory.Directory.source,EntryDirectory.Directory.rows,
    TruncatedDirectory.Template.file,Query.template_,EntryDirectory.Template.file,EntryDirectory.Template.rows,
    OwnedTruncatedEntry.Atom.file,OwnedEntryFile.Atom.file,Source.site,List.ofFn_succ,
    QuotientRecovery.FoldFiles.frames,Code.field]
theorem private_row:DensePacketRing.Timed Query.raw (fun a=>[RankReduction.Tape.bit (a.p.net.lval (vertex a.p.a a.site) a.σ)])
    (fun a=>2^(a.p.a.hidden a.v)+1):=by
  have timed:=DensePacketRing.Timed.pre row_program (TruncatedDirectory.complete.reindex Query.machine) (fun _=>Nat.succ_pos _)
  apply timed.congr_;intro a
  refine a.reply.trans (Eq.trans ?_ (congrArg List.singleton (nativeRow a.p a.site a.σ)).symm)
  change [RankReduction.Tape.bit a.parity]=[decide ((if RankReduction.Tape.bit a.parity then (1:StatePath.Bit) else 0)≠0)]
  cases RankReduction.Tape.bit a.parity <;>decide
end Paper7.NormalBarrier.BinaryPath.PriorPorts
#print axioms Paper7.NormalBarrier.BinaryPath.PriorPorts.private_row
