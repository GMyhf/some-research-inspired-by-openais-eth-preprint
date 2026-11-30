import MeasuredDirectRows
import ChronologySuccessorBound

noncomputable section
namespace Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.DiagonalCompose.GeometryRootABI
open NativeDfsControl.Files NativeDfsActive NativeDfsActive.Direct
open DefinitionalCNF PermissionDiagonalOrder

def K (q : SignedThree) := q.n+total q.cnf
def C (q : SignedThree) := q.cnf.length
def ec (q : SignedThree) := 2*total q.cnf+4*K q
def vc (q : SignedThree) := K q+C q+K q
def hc (q : SignedThree) := 1+(total q.cnf+2*K q)

def oldCoordinate (q : SignedThree) (e : Nat) (he : e<2*total q.cnf) : Inverse.Locate :=
  ⟨q,⟨e/2,by omega⟩⟩

def oldVal (q : SignedThree) (e : Nat) (he : e<2*total q.cnf) : Nat :=
  if e%2=0 then q.n+e/2 else K q+(Inverse.target (oldCoordinate q e he)).1.val

def oldSign (q : SignedThree) (e : Nat) (he : e<2*total q.cnf) : Bool :=
  if e%2=0 then false else
    (Paper7.GlobalLayout.CNFPorts.lit (literalAt q (Inverse.target (oldCoordinate q e he)))).value.2

def cycleAt (q : SignedThree) (e : Fin (ec q)) (he : ¬e.val<2*total q.cnf) : CycleWire :=
  ⟨q,e.val,Nat.le_of_not_lt he,e.isLt⟩

theorem leftOldBound (q : SignedThree) (e : Nat) (he : e<2*total q.cnf) :
    oldVal q e he<vc q := by
  unfold oldVal vc K C
  split
  · omega
  · have fit : (Inverse.target (oldCoordinate q e he)).1.val < q.cnf.length := (Inverse.target (oldCoordinate q e he)).1.isLt
    omega

theorem leftCycleBound (a : CycleWire) : cycleLeft a<vc a.q := by
  have fit := (clone a).i.isLt
  change ordinal a<a.q.n+total a.q.cnf at fit
  have succ := next_bound (clone a)
  change next (clone a)<a.q.n+total a.q.cnf at succ
  unfold cycleLeft vc K C
  split
  · split <;> omega
  · omega

def xcoord (q : SignedThree) (e : Fin (ec q)) : Fin (vc q) :=
  if he : e.val<2*total q.cnf then ⟨oldVal q e.val he,leftOldBound q e.val he⟩
  else ⟨cycleLeft (cycleAt q e he),leftCycleBound (cycleAt q e he)⟩

def graphSign (q : SignedThree) (e : Fin (ec q)) : Bool :=
  if he : e.val<2*total q.cnf then oldSign q e.val he else cycleX (cycleAt q e he)

def ycoord (q : SignedThree) (e : Fin (ec q)) : Fin (hc q) :=
  ⟨1+e.val/2,by
    have b := e.isLt
    change e.val<2*total q.cnf+4*K q at b
    change 1+e.val/2<1+(total q.cnf+2*K q)
    omega⟩

def graph (p0 H dt : Nat) (full : Bool) (q : SignedThree) : OriginalGraph :=
  ⟨ec q,vc q,hc q,xcoord q,ycoord q,fun e=>decide (e.val%2=1),graphSign q,
    1,1,nominalWidth q p0 H dt full,1,chronoDescriptor q⟩

/-- No supplied vertex bytes, order certificate, field readers, or query padding.
The mathematical callback entry is a parameter but is not used by the sender. -/
theorem concrete_query (p0 H dt : Nat) (full : Bool)
    (entry : ∀ q : SignedThree,
      Fin (vc q+hc q) → List Bool → Nat → FinitePrecision.Word (nominalWidth q p0 H dt full)) :
    Prints signedBytes (fun q=>(Problem.mk (graph p0 H dt full q) (entry q)).source) := by
  let G : SignedThree → Problem := fun q=>⟨graph p0 H dt full q,entry q⟩
  have es : ∀ q, (G q).g.E=2*total q.cnf+4*(q.n+total q.cnf) := fun _=>rfl
  apply direct_query_from_fields G p0 H dt full es
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
  · intro a
    have he : a.1.2.val<2*total a.1.1.cnf := a.property
    constructor
    · change oldLeft a=(xcoord a.1.1 a.1.2).val
      rw [xcoord,dif_pos he]
      rfl
    · change oldX a=graphSign a.1.1 a.1.2
      rw [graphSign,dif_pos he]
      rfl
  · intro a
    have he : ¬a.val.2.val<2*total a.val.1.cnf := of_decide_eq_false a.property
    constructor
    · change cycleLeft (OfCycle es a)=(xcoord a.val.1 a.val.2).val
      rw [xcoord,dif_neg he]
      rfl
    · change cycleX (OfCycle es a)=graphSign a.val.1 a.val.2
      rw [graphSign,dif_neg he]
      rfl
  · intro a
    rfl
  · intro a
    rfl

#print axioms concrete_query
end Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical