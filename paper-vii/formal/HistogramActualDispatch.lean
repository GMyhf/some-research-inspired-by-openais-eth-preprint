import HistogramDispatch
import HistogramFastHeader

/-! Real, fixed histogram leaf dispatcher on the chronological physical
file. The clock is priced on every entire low-width jet result. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
namespace Paper7.DiagonalCompose.HistogramActualDispatch
open NativeDfsControl.Files NativeDfsActive.Direct NativeValueOracle.CNFPad
open CircuitLanguages Preparation ReductionLanguages WordClass.Physical
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open NativeDfsLeaf.OwnerFile
open Paper7.DiagonalClockAudit.HistogramEntryFile

abbrev Q := MeasuredEdges.SignedThree

def base (p H dt : ℕ) (full : Bool) (q : Q) : Problem :=
  ChronologicalConcrete.exactProblem p H dt full q

def inputRows (p H dt : ℕ) (full : Bool) (q : Q) : HistogramFastHeader.Entry (base p H dt full q) :=
  fun i bits k =>
    let j := (publicSourceJob q).1
    let h := base p H dt full q
    coeff (HistogramFastHeader.width h)
      (HistogramDispatch.exponent (HistogramFastHeader.radix h)
        (RowSelector.right j i.val) (RowSelector.activity j i.val) bits) k
      (HistogramDispatch.allowed (RowSelector.right j i.val)
        (RowSelector.activity j i.val) bits (RowSelector.signList j i.val))

def problem (p H dt : ℕ) (full : Bool) (q : Q) : Problem :=
  HistogramFastHeader.native (base p H dt full q) (inputRows p H dt full q)

theorem query (p H dt : ℕ) (full : Bool) :
    Prints signedBytes (fun q=>(problem p H dt full q).source) :=
  HistogramFastHeader.fromSigned p H dt full (inputRows p H dt full)

theorem callbackPrinted (p H dt : ℕ) (full : Bool) :
    let G := problem p H dt full
    Prints (fun z : Dispatch.StarAt G=>Dispatch.request (G z.1) z.2)
      (fun z=>HistogramDispatch.answer (G z.1) z.2) := by
  let G := problem p H dt full
  let B := base p H dt full
  let Y := Dispatch.StarAt G
  let j := fun z : Y=>(publicSourceJob z.1).1
  let cert := fun z : Y=>ChronologicalConcrete.certBytes z.1
  let bits := fun z : Y=>(Query.mk (G z.1).geom z.2.1 z.2.2).ports
  let w := fun z : Y=>(G z.1).g.width
  let v := fun z : Y=>z.2.2.val
  let label := fun z : Y=>CircuitEncoding.Code.field (w z) (v z)
  let src := fun z : Y=>Dispatch.request (G z.1) z.2
  have sep := LocalDescriptor.physical_separation (fun z : Y=>raw (j z)) cert label bits
  have rawFile : Prints src (fun z=>raw (j z)) := sep.first
  have nameFile : Prints src label := sep.second.second.first
  have spinFile : Prints src bits := sep.second.second.second
  have fits (z : Y) : v z<2^w z := RawDispatcher.vertex_fit (G z.1) z.2.2
  have limit (z : Y) : v z≤8*(raw (j z)).length := by
    apply RawDispatcher.vertex_cap (publicSourceJob z.1) (v z)
    have fit := z.2.2.isLt
    change v z<vc z.1+hc z.1 at fit
    change v z<(z.1.n+PermissionDiagonalOrder.total z.1.cnf)+
      (z.1.cnf.length+(z.1.n+PermissionDiagonalOrder.total z.1.cnf))+
      1+(PermissionDiagonalOrder.total z.1.cnf+
        2*(z.1.n+PermissionDiagonalOrder.total z.1.cnf))
    unfold vc hc K C at fit
    omega
  obtain ⟨side,tag,origTag⟩ := RowSelector.from_named_bytes j cert bits w v
    (fun z=>(publicSourceJob z.1).property) fits limit
  have signs := RowSelector.signs_from src j w v rawFile nameFile origTag
    (fun z=>(publicSourceJob z.1).property) fits
  have E₀ := measured_edges B (fun q=>rfl)
  have E : Num src (fun z=>(B z.1).g.E) :=
    rawFile.then_ (E₀.reindex (fun z : Y=>z.1))
  have P : Num src (fun z=>HistogramFastHeader.width (B z.1)) :=
    E.successor.successor
  have R := HistogramFastHeader.radixPrinted src (fun z : Y=>B z.1) E
  have L := HistogramFastHeader.jetsPrinted src (fun z : Y=>B z.1) E
  have result := HistogramDispatch.physical src
    (fun z=>HistogramFastHeader.width (B z.1)) (fun z=>HistogramFastHeader.jets (B z.1))
    (fun z=>HistogramFastHeader.radix (B z.1))
    (fun z=>RowSelector.right (j z) (v z)) (fun z=>RowSelector.activity (j z) (v z))
    bits (fun z=>RowSelector.signList (j z) (v z))
    P L R (fun z=>by change 1≤(B z.1).g.E+2; omega) side tag spinFile signs
  exact result.congr (fun z=>rfl)

theorem leaf (p H dt : ℕ) (full : Bool) :
    ∃D : Decider, ∃d : Fin D.k, ∃C e : Nat, ∀ (q : Q),
      let h := problem p H dt full q
      let T := C*(Dispatch.peakRequest h+1)^e
      h.valid D d T T :=
  HistogramDispatch.valid_from_print (problem p H dt full) (callbackPrinted p H dt full)

#print axioms query
#print axioms callbackPrinted
#print axioms leaf
end Paper7.DiagonalCompose.HistogramActualDispatch
