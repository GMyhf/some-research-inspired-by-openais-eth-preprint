import Paper7.NormalBarrierBinaryPathGatePorts
/-! Execute the three-port copy tensors and the two-port
bipartite equality tensors on the actual native incident-word interface. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.NativePorts
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeValueOracle
open BitPath StatePath Geometry WordClass.Physical QuadraticVerifier
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
structure Row where
  x:Experiment
  v:Vertex x.a
  σ:Fin (Links x.a*2)→Bool
def Row.spin (p:Row):LocalSpin.Query:=⟨p.x.graph,(vertex p.x.a p.v).val,p.σ⟩
def Row.raw (p:Row):=p.spin.key false
def Row.y (p:Row):Wire p.x.a→Bool:=reading p.x.job p.v p.σ
theorem Row.real {A:Type} {src:A→Word} (q:A→Row) (raw:Prints src (Row.raw∘q)) (e:(a:A)→Wire (q a).x.a) (side:Bool)
    (num:Num src (fun a=>(wire (q a).x.a (e a)).val))
    (incident:∀a,BitPath.endpoint (q a).x.q.host (e a) side=(q a).v):Flag src (fun a=>(q a).y (e a)):=by
  let p:=fun z=>(q z).x.job
  let idx:=fun z=>half (p z).a (e z,side)
  have yes (z:A):((q z).spin).keep false (idx z)=true:=by
    change decide ((vertex (p z).a (q z).v).val=((p z).left (half (p z).a (e z,side))).val)=true
    rw [Job.left,Equiv.symm_apply_apply]
    exact decide_eq_true (congrArg (fun v=>(vertex (p z).a v).val) (incident z).symm)
  apply (LocalSpin.port false (Row.spin∘q) idx raw (GatePorts.halfNum (p:=p) (e:=e) side num) yes).congr
  intro z;exact congrArg List.singleton (port_bit (p z) (q z).v (q z).σ (e z) side (incident z)).symm
structure CopyAt where
  x:Experiment
  i:Fin x.a.width
  σ:Fin (Links x.a*2)→Bool
def CopyAt.row (p:CopyAt):Row:=⟨p.x,BitPath.tap p.i,p.σ⟩
def CopyAt.raw (p:CopyAt):=p.row.raw
def CopyAt.job (p:CopyAt):Tap:=⟨p.row.y (BitPath.old (p.x.q.wire p.i)),p.row.y (BitPath.stub p.i),p.row.y (BitPath.copy p.i)⟩
theorem CopyAt.entry:Prints CopyAt.raw (fun p=>[RankReduction.Tape.bit (p.x.job.net.lval (vertex p.x.a p.row.v) p.σ)]):=by
  let src:=CopyAt.raw
  have ctx:Prints src (fun p=>p.x.job.input):=(copy src).first.second.second.first
  have size:=ctx.then_ (oldRows.reindex (fun p:CopyAt=>p.x.job))
  have i:Num src (fun p=>p.i.val):=by
    apply (subNum (copy src).second.first size).congr;intro p;apply congrArg tally
    change (p.x.a.graph.V+p.x.a.graph.H+p.i.val)-(p.x.a.graph.V+p.x.a.graph.H)=p.i.val;omega
  have E:=ctx.then_ (oldE.reindex (fun p:CopyAt=>p.x.job))
  have W:=ctx.then_ (marks.reindex (fun p:CopyAt=>p.x.job))
  have old:Num src (fun p=>(p.x.q.wire p.i).val):=(ctx.both i).then_ (tapName.reindex (fun p:CopyAt=>(⟨p.x.job,p.i⟩:Geometry.Mark)))
  have r:Prints src (Row.raw∘CopyAt.row):=copy src
  have a:=Row.real CopyAt.row r (fun p=>BitPath.old (p.x.q.wire p.i)) true old (fun p=>by
    change (BitPath.wireAt p.x.q.host (p.x.q.host.wire p.i)).elim _ _=_
    rw [BitPath.wireAt_named p.x.q.host p.x.separate];rfl)
  have b:=Row.real CopyAt.row r (fun p=>BitPath.stub p.i) false (E.tallyAdd i) (fun _=>rfl)
  have c:=Row.real CopyAt.row r (fun p=>BitPath.copy p.i) false (E.tallyAdd (W.tallyAdd i)) (fun _=>rfl)
  have body:Prints src (Tap.source∘CopyAt.job):=a.both (b.both c)
  apply (body.then_ (Tap.output.reindex CopyAt.job)).congr;intro p
  have table_:=row_reply p.x.q.host p.x.kit.seed (.inl p.i) (localBits p.x.job p.row.v p.σ)
  exact table_.trans (congrArg List.singleton (nativeRow p.x.job p.row.v p.σ)).symm

structure Column where
  x:Experiment
  e:Wire x.a
  σ:Fin (Links x.a*2)→Bool
def Column.spin (p:Column):LocalSpin.Query:=⟨p.x.graph,(wire p.x.a p.e).val,p.σ⟩
def Column.raw (p:Column):=p.spin.key true
theorem Column.bit (side:Bool):Flag Column.raw (fun p=>halfBit p.x.job p.σ p.e side):=by
  have id_:Num Column.raw (fun p=>(wire p.x.a p.e).val):=(copy Column.raw).second.first
  have num:=GatePorts.halfNum (p:=fun p:Column=>p.x.job) (e:=Column.e) side id_
  apply LocalSpin.port true Column.spin (fun p=>half p.x.a (p.e,side)) (copy Column.raw) num
  intro z
  change decide ((wire z.x.a z.e).val=(z.x.job.right (half z.x.a (z.e,side))).val)=true
  rw [Job.right]
  change decide ((wire z.x.a z.e).val=(wire z.x.a (((half z.x.a).symm ((half z.x.a) (z.e,side))).1)).val)=true
  rw [Equiv.symm_apply_apply];exact decide_eq_true rfl
theorem Column.entry:Prints Column.raw (fun p=>[RankReduction.Tape.bit (p.x.job.net.rval (wire p.x.a p.e) p.σ)]):=by
  let job_:=fun p:Column=>(halfBit p.x.job p.σ p.e false,halfBit p.x.job p.σ p.e true)
  have key:Prints Column.raw (eqSource∘job_):=(Column.bit false).both (Column.bit true)
  apply (key.then_ (eqFile.reindex job_)).congr;intro p
  refine Eq.trans ?_ (congrArg List.singleton (nativeCol p.x.job p.e p.σ)).symm;rfl
end Paper7.NormalBarrier.BinaryPath.NativePorts
#print axioms Paper7.NormalBarrier.BinaryPath.NativePorts.CopyAt.entry
#print axioms Paper7.NormalBarrier.BinaryPath.NativePorts.Column.entry
