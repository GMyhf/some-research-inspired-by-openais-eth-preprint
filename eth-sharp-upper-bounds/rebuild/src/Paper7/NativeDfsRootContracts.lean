import Paper7.NativeDfsRootedLeaf
import Paper7.NativeDfsCombinedPort
import Paper7.NativeDfsArchiveDispatch
/-! At original vertices the archive key, full id and port suffix
are consequences of the physically initialized root directory.
A local solver is called only on the original descriptor and the
original incident-bit word. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.Directory.Creation
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLeaf.OwnerFile NativeDfsLeaf.LocalCall
open NativeDfsLagrange.Original PermissionModulusSchedule PermissionJetRingRegisters
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure RootVisit where
  graph:OriginalGraph
  spin:Fin graph.E→Bool
  vertex:Fin (graph.V+graph.H)
  coefficients:ℕ→FinitePrecision.Word graph.p

def RootVisit.q (v:RootVisit):Query:=⟨v.graph.start.geom,v.spin,v.vertex⟩
def RootVisit.job (v:RootVisit):RootEntry:=
  let g:=v.graph
  ⟨PermissionModulusLift.lifted g.s,PermissionModulusLift.monic g.s,n0 g.s,real_degree g.s,g.p,g.p,g.ell,le_rfl,
    g.descriptor,CircuitEncoding.Code.field g.width v.vertex.val,v.q.ports,v.coefficients⟩
def RootVisit.address (v:RootVisit):Archive.Address:=
  ⟨v.graph.width,1,0,v.vertex.val,by decide,Nat.two_pow_pos _,fun _=>v.graph.head,
    Rooted.work v.graph.start,v.q.ports⟩

def RootVisit.lookup (v:RootVisit):Lookup where
  site:=Sum.inl v.job
  owner:=v.address
  key:=rfl
  live:=by
    change Files.pair (tally v.graph.p) (Files.pair (tally v.graph.ell) (tally (degree v.graph.s)))=
      Files.pair (tally v.graph.p) (Files.pair (tally v.graph.ell) (tally (n0 v.graph.s+1)))
    rw [dim]
  name:=rfl
  spins:=rfl

theorem RootVisit.physicalSource (v:RootVisit):v.lookup.source=v.q.word:=by
  let g:=v.graph
  have stored:=g.book
  change Files.pair (Files.pair (Rooted.work g.start) (Files.pair (tally g.width) (Archive.book (Archive.frames g.width 1 (fun _=>g.head)))))
    ((CircuitEncoding.Code.field g.width 0++CircuitEncoding.Code.field g.width v.vertex.val)++v.q.ports)=
    Files.pair (Files.pair (Rooted.work g.start) (Files.pair (tally g.width) g.archive))
    ((CircuitEncoding.Code.field g.width 0++CircuitEncoding.Code.field g.width v.vertex.val)++v.q.ports)
  rw [stored]

theorem RootVisit.value (v:RootVisit):result v.lookup.site=block v.graph.s v.graph.p v.graph.ell
    (RootWord.lift (PermissionModulusLift.lifted v.graph.s) v.graph.p v.graph.ell v.coefficients):=by
  let g:=v.graph;let f:=PermissionModulusLift.lifted g.s
  let a:=array f (PermissionModulusLift.monic g.s) (real_degree g.s) (RootWord.lift f g.p g.ell v.coefficients)
  change PermissionCoordinateInput.xBlock g.p g.ell (n0 g.s+1) a=PermissionCoordinateInput.xBlock g.p g.ell (degree g.s) a
  rw [dim]

theorem RootVisit.answer (v:RootVisit):returned v.lookup.site=PermissionCoordinateInput.words v.graph.p v.graph.ell v.coefficients:=rfl

theorem RootVisit.original (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(v:RootVisit) (t W:ℕ),
    FileCall.Returns D d (Fields.word v.job.metadata.request) (Fields.word v.job.answer) t W→
    let P:=C*(v.q.word.length+(source (Sum.inl v.job)).length+v.job.answer.length+1)^e
    ∃u≤P+t,FileCall.Returns Z o (Fields.word v.q.word)
      (Fields.word (block v.graph.s v.graph.p v.graph.ell (RootWord.lift (PermissionModulusLift.lifted v.graph.s) v.graph.p v.graph.ell v.coefficients))) u (P+W):=by
  obtain ⟨Z,o,C,e,run_⟩:=archived D d D d
  refine ⟨Z,o,C,e,?_⟩;intro v t W done_
  have actual:=run_ v.lookup t W done_
  rw [v.physicalSource,v.value] at actual
  exact actual
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.RootVisit.original
