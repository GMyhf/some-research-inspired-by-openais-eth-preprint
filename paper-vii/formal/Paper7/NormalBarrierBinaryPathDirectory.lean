import Paper7.NormalBarrierBinaryPathBudget
/-! The graph descriptor shares one sampled coordinate bank, one
irreducible modulus and one dual word. A state-block request supplies
only its own witness and state port bits beside that immutable file. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Directory
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open StatePath LiteralBasis QuadraticVerifier
open RankReduction.Tape (bit)
attribute [local irreducible] Prints Computes
structure BlockAt where
  seedFile:Public
  prior:Word
  i:Fin (groups seedFile.w (bundleBits seedFile.w))
  bits_:Fin seedFile.w→Bool
  x:State (bundleBits seedFile.w)
  y:State (bundleBits seedFile.w)
def BlockAt.job (a:BlockAt):Block:=⟨a.seedFile.w,a.seedFile.seed.1,a.bits_,a.i,a.x,a.y⟩
def BlockAt.descriptor (a:BlockAt):=pair a.prior a.seedFile.cached
def BlockAt.localWord (a:BlockAt):=pair (tally a.i.val) (pair a.job.localBits (pair (List.ofFn a.x) (List.ofFn a.y)))
def BlockAt.key (a:BlockAt):=pair a.descriptor a.localWord
theorem BlockAt.prepare:Prints BlockAt.key (Block.prepared∘BlockAt.job):=by
  let p:=copy BlockAt.key
  have cached:Prints BlockAt.key (fun x=>x.seedFile.cached):=p.first.second
  have bank:Prints BlockAt.key (fun x=>x.job.weights):=by
    apply cached.second.second.first.congr;intro x
    unfold Block.weights
    apply congrArg OwnedTemplateFiles.table;funext i;exact (x.seedFile.weight i).symm
  exact cached.first.both (cached.second.first.both (bank.both p.second))
theorem BlockAt.entry:Prints BlockAt.key (fun a=>[bit (StatePath.entry (B a.seedFile.w) (enough_states a.seedFile.w)
    (multiplier a.seedFile.seed.1 a.bits_ a.i) a.x a.y)]):=
  BlockAt.prepare.then_ (Block.stored_callback.reindex BlockAt.job)
structure EndAt where
  seedFile:Public
  prior:Word
  s:State (bundleBits seedFile.w)
def EndAt.job (a:EndAt):EndPoint:=⟨a.seedFile.w,a.seedFile.seed.2,a.s⟩
def EndAt.key (a:EndAt):=pair (pair a.prior a.seedFile.cached) (List.ofFn a.s)
theorem EndAt.entry:Prints EndAt.key (fun a=>[a.job.bit]):=by
  let p:=copy EndAt.key
  have seed:Prints EndAt.key (fun a=>a.seedFile.raw):=p.first.second.second
  have f:=seed.second.second.congr (fun a=>(a.seedFile.functionWord).symm)
  exact (seed.first.both (f.both p.second)).then_ (EndPoint.output.reindex EndAt.job)
end Paper7.NormalBarrier.BinaryPath.Directory
#print axioms Paper7.NormalBarrier.BinaryPath.Directory.BlockAt.entry
#print axioms Paper7.NormalBarrier.BinaryPath.Directory.EndAt.entry
