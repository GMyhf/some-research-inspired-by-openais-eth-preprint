import Paper7.NormalBarrierBinaryPathNativeTaps
/-! The two boundary tensors read the native first or last bundle in
least-significant-bit order. The final coefficient is read from the
public fair bits in the very same numbered graph descriptor. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.NativePorts
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeValueOracle
open BitPath StatePath Geometry WordClass.Physical QuadraticVerifier LiteralBasis
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
structure Boundary where
  x:Experiment
  σ:Fin (Links x.a*2)→Bool
def Boundary.v (final:Bool) (p:Boundary):Vertex p.x.a:=if final then BitPath.finish else BitPath.start
def Boundary.row (final:Bool) (p:Boundary):Row:=⟨p.x,p.v final,p.σ⟩
def Boundary.raw (final:Bool) (p:Boundary):=(p.row final).raw
def Boundary.t (final:Bool) (p:Boundary):Fin (Blocks p.x.a+1):=if final then Fin.last _ else 0
def Boundary.bits (final:Bool) (p:Boundary):=BitPath.state (p.row final).y (p.t final)
theorem Boundary.bundle (final:Bool):Prints (Boundary.raw final) (fun p=>List.ofFn (p.bits final)):=by
  let src:=Boundary.raw final
  let width:=fun p:Boundary=>Width p.x.a
  let at_:=indexed src width
  let who:=fun k:At width=>(k.1.row final)
  have ctx:Prints src (fun p=>p.x.job.input):=(copy src).first.second.second.first
  have input:Prints at_ (fun k=>k.1.x.job.input):=(copy at_).first.then_ (ctx.reindex Sigma.fst)
  have asRow:Prints at_ (Row.raw∘who):=(copy at_).first
  have E:=input.then_ (oldE.reindex (fun k:At width=>k.1.x.job))
  have W:=input.then_ (marks.reindex (fun k:At width=>k.1.x.job))
  have b:=input.then_ (Geometry.bits.reindex (fun k:At width=>k.1.x.job))
  have group:=input.then_ (blocks.reindex (fun k:At width=>k.1.x.job))
  have t:Num at_ (fun k=>(k.1.t final).val):=by cases final <;>first | exact constant _ (tally 0) | exact group
  have code:=E.tallyAdd (W.tallyAdd (W.tallyAdd ((copy at_).second.tallyAdd (ChoiceGrid.multiply b t))))
  have endpoint (k:At width):BitPath.endpoint k.1.x.q.host (BitPath.bundle (k.1.t final) k.2) final=k.1.v final:=by
    cases final <;>simp [Boundary.t,Boundary.v,BitPath.endpoint]
  have single:=Row.real who asRow (fun k:At width=>BitPath.bundle (k.1.t final) k.2) final code endpoint
  exact vector src width (Boundary.bits final) (ctx.then_ (Geometry.bits.reindex (fun p:Boundary=>p.x.job))) single
theorem Boundary.startFile:Prints (Boundary.raw false) (fun p=>[RankReduction.Tape.bit
    (p.x.job.net.lval (vertex p.x.a (p.v false)) p.σ)]):=by
  let job_:=fun p:Boundary=>(⟨p.x.a.width,p.bits false⟩:StartPoint)
  have ctx:Prints (Boundary.raw false) (fun p=>p.x.job.input):=(Files.copy _).first.second.second.first
  have key:Prints (Boundary.raw false) (StartPoint.source∘job_):=
    (ctx.then_ (marks.reindex (fun p:Boundary=>p.x.job))).both (Boundary.bundle false)
  apply (key.then_ (StartPoint.output.reindex job_)).congr;intro p
  have table_:=row_reply p.x.q.host p.x.kit.seed (.inr (.inr false)) (localBits p.x.job (p.v false) p.σ)
  exact table_.trans (congrArg List.singleton (nativeRow p.x.job (p.v false) p.σ)).symm
theorem Boundary.endFile:Prints (Boundary.raw true) (fun p=>[RankReduction.Tape.bit
    (p.x.job.net.lval (vertex p.x.a (p.v true)) p.σ)]):=by
  let job_:=fun p:Boundary=>(⟨p.x.kit,p.x.job.input,p.bits true⟩:Directory.EndAt)
  have descriptor:Prints (Boundary.raw true) (fun p=>p.x.directory):=(Files.copy _).first.second.second
  have key:Prints (Boundary.raw true) (Directory.EndAt.key∘job_):=descriptor.both (Boundary.bundle true)
  apply (key.then_ (Directory.EndAt.entry.reindex job_)).congr;intro p
  have table_:=row_reply p.x.q.host p.x.kit.seed (.inr (.inr true)) (localBits p.x.job (p.v true) p.σ)
  exact table_.trans (congrArg List.singleton (nativeRow p.x.job (p.v true) p.σ)).symm
end Paper7.NormalBarrier.BinaryPath.NativePorts
#print axioms Paper7.NormalBarrier.BinaryPath.NativePorts.Boundary.startFile
#print axioms Paper7.NormalBarrier.BinaryPath.NativePorts.Boundary.endFile
