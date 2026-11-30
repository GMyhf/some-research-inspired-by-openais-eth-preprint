import ConcreteChronologicalGraph
import NativeRawDispatcher

/-! A fixed ordinary leaf dispatcher for the physically emitted
chronological graph, rather than a leaf callback supplied by the user.
The semantic PackedGraph→OrderedRows binding is a separate theorem. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF PermissionDiagonalOrder
open NativeDfsControl.Files NativeDfsActive.Direct
open NativeValueOracle.CNFPad
open CircuitLanguages Preparation ReductionLanguages
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.DiagonalFrontend

def certBytes (q : SignedThree) :=
  CertificateBytes.numbers (chronology q.n (total q.cnf)).fibers ++
    CertificateBytes.numbers (chronology q.n (total q.cnf)).carrier

def exactEntry (p0 H dt : Nat) (full : Bool) (q : SignedThree)
    (i : Fin (vc q+hc q)) (bits : List Bool) (_ : Nat) :
    FinitePrecision.Word (nominalWidth q p0 H dt full) :=
  let j := (publicSourceJob q).1
  let S := CP131.DiagonalRaw.actual q.cnf p0 H dt full
  Dispatch.coefficient S.width S.d S.twos S.threes S.fives
    (RowSelector.right j i.val) (RowSelector.activity j i.val)
    bits (RowSelector.signList j i.val)

def exactProblem (p0 H dt : Nat) (full : Bool) (q : SignedThree) : Problem :=
  ⟨ChronologyPhysical.graph p0 H dt full q,exactEntry p0 H dt full q⟩

theorem original_query (p0 H dt : Nat) (full : Bool) :
    Prints signedBytes (fun q=>(exactProblem p0 H dt full q).source) :=
  concrete_query p0 H dt full (exactEntry p0 H dt full)

theorem actual_leaf (p0 H dt : Nat) (full : Bool) :
    ∃D : Decider, ∃o : Fin D.k, ∃C e : Nat, ∀q,
      let h := exactProblem p0 H dt full q
      let T := C*(Dispatch.peakRequest h+1)^e
      h.valid D o T T := by
  let h := exactProblem p0 H dt full
  have surface : ∀q,(h q).g.descriptor=pair (raw (publicSourceJob q).1) (certBytes q) := fun _=>rfl
  have left : ∀q,(h q).g.V=RowSelector.leftSize (publicSourceJob q).1 := by
    intro q
    change q.n+total q.cnf+q.cnf.length+(q.n+total q.cnf)=
      (q.n+total q.cnf)+(q.cnf.length+(q.n+total q.cnf))
    omega
  have right : ∀q,(h q).g.H=1+(total (publicSourceJob q).1.F+
      2*RowSelector.copies (publicSourceJob q).1) := fun _=>rfl
  have done_ := RawDispatcher.actual_stars h publicSourceJob certBytes p0 H dt full surface left right
  obtain ⟨D,o,C,e,done⟩ := Dispatch.valid_from_print h (fun _=>rfl) done_ (fun _=>rfl)
  exact ⟨D,o,C,e,fun q=>done q _ (Dispatch.ask_bound (h q))⟩

#print axioms original_query
#print axioms actual_leaf
end Paper7.DiagonalCompose.ChronologicalConcrete
