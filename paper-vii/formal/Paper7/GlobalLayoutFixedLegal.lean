import Paper7.GlobalLayoutFixedReply
import Paper7.GlobalLayoutPointMeaning
import Paper7.NativeDfsHistoryTree

/-! The canonical source sweep emits each point in the multivalued relation
once. The finite-ring block emitted there is precisely the relation's word
at the prescribed tapered precision, including both basis coordinates. -/
noncomputable section
namespace Paper7.GlobalLayout.FixedLegal
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive NativeDfsActive.History
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeMesh NativePackets NativeBudget NativeShadow NativeDfsSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

def index (b:Level) (t:b.z.points) (j:Fin (b.q t).N):b.frozen.Probe:=Fin.cast (b.arity_count t).symm j
def reply (b:Level):Relation.Reply b.ring (Placed.net b.s b.L b.H) (b.z.p-1):=Relation.report b.numeric _ b.frozen
theorem legal (b:Level):Relation.Legal b.numeric (b.z.p-1) (reply b):=Relation.legal_report b.numeric (b.z.p-1) b.frozen
theorem width (b:Level) (t:b.z.points):b.frozen.index (b.z.p-1) t+1=b.w t:=by
  change (b.z.p-1)+extra (wires b.F.P) t+1=b.z.p+extra b.s.E t
  rw [Placed.wire_number b.s b.L b.H];have hp:0<b.z.p:=b.mesh.parent.ppos;omega

theorem sample (b:Level) (t:b.z.points) (j:Fin (b.q t).N):
    b.e t (Words.transfer (width b t) ((reply b).samples t (index b t j)))=
      (b.q t).sample (b.values t) j.val:=by
  let v:b.ring:=(localPoly b.F t).eval (b.arg j.val)
  change b.e t (Words.transfer (width b t) (NativeWords.reduce b.ring _ v))=_
  exact (congrArg (fun q=>b.e t q) (Words.transfer_reduce (width b t) v)).trans (b.ordinate t j).symm

def address (b:FixedReply.Root) (t:b.level.z.points):FixedReply.Ix:=⟨b,Point.Menu.number t⟩
theorem visits (b:FixedReply.Root) (t:b.level.z.points):PublicSweep.kept (FixedReply.ix (address b t))=true ∧
    PublicSweep.pick (FixedReply.ix (address b t))=t:=by
  have h:PublicSweep.kept (FixedReply.ix (address b t))=true:=
    (NativePhysicalSlots.member ..).mp (Point.Menu.belongs t)
  refine ⟨h,?_⟩
  apply Subtype.ext;rw [PublicSweep.pick,dif_pos h];exact Point.Menu.number_slot t

theorem once (b:FixedReply.Root) (i:Fin (PublicSweep.N b.level)) (h:PublicSweep.kept ⟨b.level,i⟩=true):
    Point.Menu.number (PublicSweep.pick ⟨b.level,i⟩)=i:=by
  apply Fin.ext;rw [show (Point.Menu.number (PublicSweep.pick ⟨b.level,i⟩)).val=(PublicSweep.pick ⟨b.level,i⟩).val.val from rfl,
    PublicSweep.choose_eq,if_pos h]

structure Original where
  h:Direct.Problem
  C:ℕ
  bounds:RootBounds h.g C
  active:Control.keeps (Depth.threshold C) h.g.start=true
  d:ℕ
  catalog:h.g.descriptor=Threshold.store h d
  degree:∀i:Fin (h.g.V+h.g.H),arity h.g.x h.g.y i.val≤d

def level (a:Original):Level:=Classical.choose ((seed_legal a.h a.bounds).active a.bounds a.active)
theorem before (a:Original):(level a).before=seed a.h:=Classical.choose_spec ((seed_legal a.h a.bounds).active a.bounds a.active)
theorem origin (a:Original):(level a).h=a.h:=congrArg Leaf.h (before a)
def root (a:Original):FixedReply.Root where
  level:=level a
  d:=a.d
  catalog:=by rw [origin];exact a.catalog
  degree:=by rw [origin];exact a.degree

def source (a:Original):=a.h.g.source

theorem boot:Prints source (FixedReply.raw∘root):=by
  apply (OriginalGraph.boot.reindex (fun a:Original=>a.h.g)).congr
  intro a;change (seed a.h).r.source=(level a).before.r.source;rw [before]

theorem original (collapse:CountsInFP):Prints source (FixedReply.reply∘root):=
  boot.then_ ((FixedReply.table collapse).reindex root)
end Paper7.GlobalLayout.FixedLegal
#print axioms Paper7.GlobalLayout.FixedLegal.sample
#print axioms Paper7.GlobalLayout.FixedLegal.visits
#print axioms Paper7.GlobalLayout.FixedLegal.original
