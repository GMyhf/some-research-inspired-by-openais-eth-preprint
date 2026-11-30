import Paper7.GlobalLayoutThreshold
import Paper7.NativeValuePublicHermite
import Paper7.NativeDfsPlacedFrozen

/-! The deterministic native chart prints the complete coordinate words at
every prescribed point and positive-multiplicity node in one charged sweep.
Each root query really executes the shared indexed local table reader. -/
noncomputable section
namespace Paper7.GlobalLayout.FixedReply
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive NativeDfsActive.History
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsNetwork NativeDfsLagrange.Original NativeDfsSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

structure Root where
  level:Level
  d:ℕ
  catalog:level.h.g.descriptor=Threshold.store level.h d
  degree:∀i:Fin (level.h.g.V+level.h.g.H),arity level.h.g.x level.h.g.y i.val≤d
def raw (a:Root):=PublicSweep.raw a.level
abbrev Ix:=(a:Root)×Fin (PublicSweep.N a.level)
def ix (p:Ix):PublicSweep.Ix:=⟨p.1.level,p.2⟩
def point (p:Ix):PublicLagrange.At:=PublicSweep.target (ix p)
def row (p:Ix):Files.Word:=pair (PublicLagrange.raw (point p)) (PublicLagrange.flat (point p))
def emitted (p:Ix):Files.Word:=if PublicSweep.kept (ix p) then pair (row p) [] else []
def data (a:Root):=(List.finRange (PublicSweep.N a.level)).flatMap (fun i=>emitted ⟨a,i⟩)
def reply (a:Root):=pair (raw a) (data a)

abbrev Probe:=PublicLagrange.Requests point
def probe (p:Probe):ModeSample.At:=PublicLagrange.query point p
abbrev Calls:=ProbeOwners.Vertex (ProbeDirect.draw probe)
def origin (c:Calls):Root:=c.1.1.1.1
def read_ (c:Calls):Read:=ProbeOwners.read_ (ProbeDirect.draw probe) c
theorem source (c:Calls):(read_ c).h=(origin c).level.h:=rfl

theorem single (collapse:CountsInFP):Prints (ModeSample.file probe) (ModeSample.value probe):=by
  apply Threshold.ordinary probe (fun c=>(origin c).d) _ _ collapse
  · intro c;change (read_ c).h.g.descriptor=Threshold.store (read_ c).h (origin c).d;rw [source];exact (origin c).catalog
  · intro c raw_;let v:=read_ c
    obtain ⟨σ,hσ⟩:=v.original_spin raw_
    change v.bs.length≤(origin c).d
    rw [←hσ,query_length]
    have cap:∀i:Fin (v.h.g.V+v.h.g.H),arity v.h.g.x v.h.g.y i.val≤(origin c).d:=by rw [show v.h=(origin c).level.h from source c];exact (origin c).degree
    exact cap (v.rootID raw_)

theorem table (collapse:CountsInFP):Prints raw reply:=by
  let at_:=PublicLagrange.file point
  have run:=ChoiceGrid.collect at_ (PublicLagrange.size_ point) (fun p j=>ModeSample.word (probe ⟨p,j⟩))
    (PublicLagrange.count_.reindex point) (single collapse)
  have whole:Prints at_ row:=(copy at_).both run
  let index_:=fun p:Ix=>pair (raw p.1) (tally p.2.val)
  have row_:Prints index_ row:=(PublicSweep.source.reindex ix).then_ whole
  have body:=MaskFile.choose (PublicSweep.flag.reindex ix) (row_.both (constant index_ [])) (constant index_ [])
  have all_:=ChoiceGrid.collect raw (fun a=>PublicSweep.N a.level) (fun a j=>emitted ⟨a,j⟩)
    (PublicSweep.high.reindex Root.level) body
  exact (copy raw).both all_

theorem numerical (p:Probe):
    (probe p).level.e (probe p).t ((probe p).level.π (probe p).t
      ((NativeShadow.localPoly (probe p).level.F (probe p).t).eval ((probe p).level.arg (probe p).j.val)))=
      ((probe p).level.q (probe p).t).sample ((probe p).level.values (probe p).t) (probe p).j.val:=
  ((probe p).level.ordinate (probe p).t (probe p).j).symm

end Paper7.GlobalLayout.FixedReply
#print axioms Paper7.GlobalLayout.FixedReply.table
#print axioms Paper7.GlobalLayout.FixedReply.numerical
