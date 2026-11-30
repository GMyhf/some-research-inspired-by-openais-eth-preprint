import Paper7.OrdinaryMenuOrderedPhysical
import Paper7.OrdinaryMenuOrderedScalarSource
import Paper7.OrdinaryMenuOrderedPrinted
import Paper7.AlgebraNativePostedRename

/-! The scheduled scalar root is the original printed ordinary file,
with exactly the public completion order. The physical isomorphism
preserves each canonical integral child and its finite word. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedScheduledPhysical
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts SourceFormula SourceHost
open NativeNetwork NativeShadow NativeShadow.Frozen NativeMesh NativeRename
open OrdinaryMenuCore.Padded OrderedExtents OrderedNativeSchedule
open scoped Classical
attribute [local irreducible] OrderedExtents.Input.F

def additional (p : OrderedExtents.Input) :=
  completionOrder (h:=OrderedNativeSchedule.batches p) p.F (OrderedNativeSchedule.row p) (OrderedNativeSchedule.col p)

def signs (p : OrderedExtents.Input) : Fin (additional p).n→Bool :=
  fixed p.F (OrderedNativeSchedule.row p) (OrderedNativeSchedule.col p) (additional p).name

def input (p : OrderedExtents.Input) (x : Port p.N p.k→Bool) :=
  OrderedCount.formula p (signs p) x

def numeric (p : OrderedExtents.Input) {k : ℕ} (F : CNF (Fin p.n⊕Fin k)) : CNF ℕ :=
  rename (fun v=>((vars (k:=k) (Order.fin p.n)).name.symm v).val) F

def scheduledFile (p : OrderedExtents.Input) (x : Port p.N p.k→Bool)
    (level arity : ℕ) : CNF ℕ :=
  let l:=NamedD.oldLabel p.F (Order.fin p.n) (OrderedJoint.places p) arity
  let c:=NamedD.subdivisionLabel p.F (Order.fin p.n) (OrderedJoint.places p) arity
  let o:=completionOrder (h:=OrdinaryMenu.batches level arity) p.F l c
  numeric p (OrderedCount.formula p (fixed p.F l c o.name) x)

theorem exact_printed_file (p : OrderedExtents.Input) (large : 2≤p.N)
    (logs : max 101000000 (SourceSchedule.cutoff 3)≤Nat.clog 2 p.N)
    (x : Port p.N p.k→Bool) :
    numeric p (input p x)=numeric p (OrderedPrinted.input p x) := by
  exact (congrArg₂ (scheduledFile p x) (OrderedCompletion.actual_level p)
    (OrderedNativeSchedule.actual_arity p large logs)).symm

variable (p : OrderedExtents.Input) (large : 2≤p.N)
  (logs : max 101000000 (SourceSchedule.cutoff 3)≤Nat.clog 2 p.N)

def physical (x : Port p.N p.k→Bool) :=
  OrderedPhysical.physical (B:=(OrderedScalarSource.Coeff p)) p (OrderedNativeSchedule.row p) (OrderedNativeSchedule.col p) (additional p).name x

def child (q : ℕ) (t : ((OrderedScalarSource.frozen p large logs)).Point) (j : ((OrderedScalarSource.frozen p large logs)).Probe) (β : ((OrderedScalarSource.frozen p large logs)).Choice q t) (g : Fin 64)
    (x : Port p.N p.k→Bool) : Net (OrderedScalarSource.Coeff p) :=
  NativeRename.postedChild (physical p x) (OrderedScalarSource.order p)
    (((OrderedScalarSource.frozen p large logs)).revalue (OrderedNativeLocal.input (B:=(OrderedScalarSource.Coeff p)) p x)) q t j β g

theorem canonical_word (q : ℕ) (t : ((OrderedScalarSource.frozen p large logs)).Point) (j : ((OrderedScalarSource.frozen p large logs)).Probe) (β : ((OrderedScalarSource.frozen p large logs)).Choice q t) (g : Fin 64)
    (x : Port p.N p.k→Bool) :
    NativeWords.reduce (OrderedScalarSource.Coeff p) (((OrderedScalarSource.frozen p large logs)).index q t+1)
      (OrderedNativeLocal.factor p (OrderedNativeSchedule.row p) (OrderedNativeSchedule.col p) (OrderedScalarSource.frozen p large logs) (OrderedScalarSource.order p) (OrderedScalarSource.basis p) q t j β g x)=
    NativeWords.reduce (OrderedScalarSource.Coeff p) (((OrderedScalarSource.frozen p large logs)).index q t+1)
      (contraction (child p large logs q t j β g x)) := by
  rw [child,NativeRename.posted_returns]
  exact NativePublicFamily.actual_words (OrderedScalarSource.order p) (OrderedScalarSource.frozen p large logs) (OrderedScalarSource.basis p)
    (fun x=>OrderedNativeLocal.input p x) q t j β g x

theorem old_wire (x : Port p.N p.k→Bool) (q : Position p.F) (bit : Bool) :
    (physical p x).edges (.inl (.inl (q,bit)))=(occurrence p.F (signs p) q,bit) :=
  OrderedPhysical.old_wire p (OrderedNativeSchedule.row p) (OrderedNativeSchedule.col p) (additional p).name x q bit

theorem old_clause (x : Port p.N p.k→Bool) (f : Fin p.F.length) :
    (physical p x).rows (.inl (.inl (.inr f)))=.inr (clause p.F (signs p) f) :=
  OrderedPhysical.old_clause p (OrderedNativeSchedule.row p) (OrderedNativeSchedule.col p) (additional p).name x f

end Paper7.OrdinaryMenuPublic.OrderedScheduledPhysical
#print axioms Paper7.OrdinaryMenuPublic.OrderedScheduledPhysical.exact_printed_file
#print axioms Paper7.OrdinaryMenuPublic.OrderedScheduledPhysical.canonical_word
#print axioms Paper7.OrdinaryMenuPublic.OrderedScheduledPhysical.old_wire
#print axioms Paper7.OrdinaryMenuPublic.OrderedScheduledPhysical.old_clause
