import MeasuredDirectGraphQuery

noncomputable section
namespace Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.DiagonalCompose.GeometryRootABI
open NativeDfsControl.Files NativeDfsActive.Direct NativeValueOracle
open DefinitionalCNF PermissionDiagonalOrder

def oldLeft {G : SignedThree → Problem} (x : OldWire G) :=
  if x.1.2.val % 2 = 0 then x.1.1.n+x.1.2.val/2
  else x.1.1.n+total x.1.1.cnf+(Inverse.target (oldLocate x)).1.val

def oldX {G : SignedThree → Problem} (x : OldWire G) : Bool :=
  if x.1.2.val % 2 = 0 then false
  else (Paper7.GlobalLayout.CNFPorts.lit (literalAt x.1.1 (Inverse.target (oldLocate x)))).value.2

/-- Physical row assembly does not use NativeRowsAgreement (which would
impose the frozen selected ordering). The only required agreements
describe the numeric vertices and bits of the graph served. -/
theorem direct_rows (G : SignedThree → Problem)
    (es : ∀ q, (G q).g.E=2*total q.cnf+4*(q.n+total q.cnf))
    (vshape : ∀ q, (G q).g.V=(q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))
    (hshape : ∀ q, (G q).g.H=1+(total q.cnf+2*(q.n+total q.cnf)))
    (old : ∀ a : OldWire G, oldLeft a=((G a.1.1).g.x a.1.2).val ∧ oldX a=(G a.1.1).g.X a.1.2)
    (cycle : ∀ a : {a : At G // oldTag a=false},
      cycleLeft (OfCycle es a)=((G a.val.1).g.x a.val.2).val ∧
      cycleX (OfCycle es a)=(G a.val.1).g.X a.val.2)
    (right : ∀ a : At G, ((G a.1).g.y a.2).val = 1+a.2.val/2)
    (flag : ∀ a : At G, (G a.1).g.Y a.2 = decide (a.2.val%2=1)) :
    Prints rawWire (fun a : At G=>edgeBytes G a.1 a.2.val) := by
  let src := rawWire (h:=G)
  let oldJob : {a : At G // oldTag a=true} → OldWire G :=
    fun a=>⟨a.val,of_decide_eq_true a.property⟩
  have co := actualOriginalLeftAndX G
  have oldL : Prints (oldRequest : OldWire G → Word)
      (fun a=>tally ((G a.1.1).g.x a.1.2).val) :=
    co.1.congr (fun a=>congrArg tally (old a).1)
  have oldF : Prints (oldRequest : OldWire G → Word)
      (fun a=>[(G a.1.1).g.X a.1.2]) :=
    co.2.congr (fun a=>congrArg (fun z : Bool=>[z]) (old a).2)
  have cycleL := (actual_cycle_fields.1.reindex (OfCycle es)).congr
    (fun a=>congrArg tally (cycle a).1)
  have cycleF := (actual_cycle_fields.2.reindex (OfCycle es)).congr
    (fun a=>congrArg (fun z : Bool=>[z]) (cycle a).2)
  have L : Prints rawWire (fun a : At G=>tally ((G a.1).g.x a.2).val) :=
    chooseOn rawWire _ oldTag (oldTagFile G) (oldL.reindex oldJob) cycleL
  have X : Prints rawWire (fun a : At G=>[(G a.1).g.X a.2]) :=
    chooseOn rawWire _ oldTag (oldTagFile G) (oldF.reindex oldJob) cycleF
  have raw : Prints src (fun a : At G=>a.1.toSigned.raw) := (copy src).first
  have V : Prints src (fun a : At G=>tally (G a.1).g.V) :=
    (raw.then_ (exactV.reindex (fun a : At G=>a.1.toSigned))).congr
      (fun a=>congrArg tally (vshape a.1).symm)
  have H : Prints src (fun a : At G=>tally (G a.1).g.H) :=
    (raw.then_ (exactH.reindex (fun a : At G=>a.1.toSigned))).congr
      (fun a=>congrArg tally (hshape a.1).symm)
  have ix : Prints src (fun a : At G=>tally a.2.val) := (copy src).second
  have half : Prints src (fun a : At G=>tally (a.2.val/2)) :=
    NativePublicNumbers.quotient_from src _ (fun _=>2) (fun _=>show 0<(2:Nat) by decide) ix (constant src (tally 2))
  have R : Prints src (fun a : At G=>tally ((G a.1).g.y a.2).val) := by
    apply half.successor.congr
    intro a
    rw [right a,Nat.add_comm]
  have Y : Prints src (fun a : At G=>[(G a.1).g.Y a.2]) := by
    apply (empty_cases (parity src _ ix) (constant _ [false]) (constant _ [true])).congr
    intro a
    rw [flag]
    have b := Nat.mod_lt a.2.val (by decide : 0<2)
    by_cases z : a.2.val%2=0
    · simp [z]
    · have one : a.2.val%2=1 := by omega
      simp [one]
  exact row_printer signedBytes G (size_print src _ V) (size_print src _ H) L R Y X

theorem direct_query_from_fields (G : SignedThree → Problem)
    (p0 H dt : Nat) (full : Bool)
    (es : ∀ q, (G q).g.E=2*total q.cnf+4*(q.n+total q.cnf))
    (vshape : ∀ q, (G q).g.V=(q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))
    (hshape : ∀ q, (G q).g.H=1+(total q.cnf+2*(q.n+total q.cnf)))
    (sc : ∀ q, (G q).g.s=1)
    (dc : ∀ q, (G q).g.delta=1)
    (lc : ∀ q, (G q).g.ell=1)
    (pc : ∀ q, (G q).g.p=nominalWidth q p0 H dt full)
    (desc : ∀ q, (G q).g.descriptor=chronoDescriptor q)
    (old : ∀ a : OldWire G, oldLeft a=((G a.1.1).g.x a.1.2).val ∧ oldX a=(G a.1.1).g.X a.1.2)
    (cycle : ∀ a : {a : At G // oldTag a=false},
      cycleLeft (OfCycle es a)=((G a.val.1).g.x a.val.2).val ∧
      cycleX (OfCycle es a)=(G a.val.1).g.X a.val.2)
    (right : ∀ a : At G, ((G a.1).g.y a.2).val = 1+a.2.val/2)
    (flag : ∀ a : At G, (G a.1).g.Y a.2 = decide (a.2.val%2=1)) :
    Prints signedBytes (fun q=>(G q).source) :=
  direct_query G p0 H dt full es vshape hshape sc dc lc pc desc
    (direct_rows G es vshape hshape old cycle right flag)

#print axioms direct_query_from_fields
#print axioms direct_rows
end Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical