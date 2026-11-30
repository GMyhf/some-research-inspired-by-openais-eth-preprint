import HistogramPostprocessor
import HistogramSlice
import HistogramSemiring
import CanonicalPacketExactResidue
import Paper7.NativePublicNumberFiles

/-! Physical postprocessing from the returned histogram paired with the same
signed input. No dimensions, matrix, auxiliary constants, or integer
coefficient arrays are given to this machine as an extra physical input. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Paper7.DiagonalClockAudit.HistogramPostPublic

open NativeDfsControl NativeDfsControl.Files DiagonalCompose DiagonalCompose.MeasuredEdges
open DiagonalCompose.MeasuredEdges.ChronologyPhysical DiagonalCompose.ChronologicalConcrete
open DiagonalCompose.ChronologicalConcrete.Packet DefinitionalCNF CNFCloning
open CircuitLanguages Preparation ReductionLanguages PermissionUniversalSoft
open PermissionUniversalPath PermissionDiagonalOriginal
open WordClass.Physical HistogramPostprocessor

abbrev m (q : SignedThree) := Fintype.card (Position (concrete q))
abbrev B (q : SignedThree) := m q+2
abbrev small (q : SignedThree) := DiagonalHistogram.lowWidth (m q)
abbrev Z (q : SignedThree) := DiagonalHistogram.histFile (formula (concrete q))
def withTail (q : SignedThree) (i : Nat) : FinitePrecision.Word (small q) :=
  if hi : i<(B q)^4 then Z q ⟨i,hi⟩ else 0
def bank (q : SignedThree) : Files.Word :=
  PermissionCoordinateInput.words (small q) ((B q)^4) (withTail q)
def src (left : SignedThree → Files.Word) (q : SignedThree) : Files.Word :=
  pair (left q) (signedBytes q)

/-- Physical slice, four matrix powers and all padding, followed by an exact
identification of the resulting whole word for the designated numbering. -/
theorem raw_to_target (rank p H dt : Nat) (full : Bool) (left : SignedThree→Files.Word)
    (returned : ∀q,left q=bank q) :
    Prints (src left) (fun q => NativeBinary.encode (Packet.width q p H dt)
      (packetValue q rank p H dt full)) := by
  let s := src left
  let a := fun q:SignedThree=>CP131.DiagonalRaw.actual q.cnf p H dt full
  let vals := fun (q:SignedThree) (i:Fin ((B q)^4)) => (Z q i).valMinAbs
  have raw : Prints s signedBytes := snd_ left signedBytes
  have ⟨width,degree,twos,threes,fives⟩ := MeasuredSchedule.fields p H dt full
  have edge : Num s (fun q=>2*m q) := by
    let g := exactProblem p H dt full
    have source := raw.then_ (original_query p H dt full)
    apply (source.then_ ((NativeDfsActive.OriginalGraph.field 0).reindex (fun q=>(g q).g))).congr
    intro q
    apply congrArg tally
    change 2*PermissionDiagonalOrder.total q.cnf+4*(q.n+PermissionDiagonalOrder.total q.cnf) =
      2*Fintype.card (Position (concrete q))
    rw [PermissionDiagonalOrder.measured,(shapes q).2]
    omega
  have low : Num s small := edge.successor.successor
  have number : Num s B := by
    have half := NativePublicNumbers.quotient_from s (fun q=>2*m q) (fun _=>2)
      (fun _=>by change 0 < (2:Nat); decide) edge (constant s (tally 2))
    apply half.successor.successor.congr
    intro q; apply congrArg tally
    change 2*m q/2+1+1=m q+2
    omega
  let r := rowSrc s B
  have got : MainUniform.Words.Out r (small∘Sigma.fst) (fun z=>vals z.1 z.2) := by
    have wide : Num r (fun z=>small z.1) := (copy r).first.then_ (low.reindex Sigma.fst)
    have packed : Prints r (fun z:Cells B=>bank z.1) :=
      (copy r).first.first.congr (fun z=>returned z.1)
    have one := HistogramSlice.read r (fun z:Cells B=>small z.1)
      (fun z=>(B z.1)^4) (fun z=>z.2.val) (fun z=>withTail z.1)
      wide (copy r).second (fun z=>z.2.isLt) packed
    apply one.computes.congr
    intro z
    simp only [withTail,dif_pos z.2.isLt,vals,ZMod.coe_valMinAbs]; rfl
  have paid := post s (fun q=>(a q).width) small B (fun q=>(a q).d)
    (fun q=>(a q).twos) (fun q=>(a q).threes) (fun q=>(a q).fives) vals
    (fun q=>MeasuredSchedule.width_lower q.cnf p H dt full) (fun q=>by change 0 < 2*(m q)+2; omega)
    (fun q=>by change 0 < m q+2; omega)
    (fun q=>DiagonalHistogram.histFile_small (formula (concrete q))
      (PermissionUniversalFormula.boolean_rows _ (every_copy_used q)))
    (raw.then_ (width.reindex publicSourceJob)) low number
    (raw.then_ (degree.reindex publicSourceJob)) (raw.then_ (twos.reindex publicSourceJob))
    (raw.then_ (threes.reindex publicSourceJob)) (raw.then_ (fives.reindex publicSourceJob)) got
  apply paid.congr
  intro q
  dsimp only [a]
  rw [same_public_header]
  have recovered : weighted (B q) (q.n+2) (vals q) =
      DiagonalHistogram.unpack (Z q) (mat^(q.n+2)) :=
    (DiagonalHistogram.unpack_flat (Z q) (mat^(q.n+2))).symm
  apply congrArg (NativeBinary.encode (Packet.width q p H dt))
  have identical : DiagonalHistogram.reconstruct (concrete q) (q.n+1)
      (Packet.width q p H dt) full (Z q)=packetValue q rank p H dt full := by
    cases full with
    | false => exact DiagonalHistogram.same_child_word _ (every_copy_used q) _ _ rank
    | true => exact DiagonalHistogram.same_full_probe _ (every_copy_used q) _ _
  apply Eq.trans _ identical
  change ((((PermissionUniversalPathRead.padding (publicLayout q p H dt full).threes (publicLayout q p H dt full).fives 0 : Nat):Int) *
    (2:Int)^(publicLayout q p H dt full).twos * weighted (B q) (q.n+2) (vals q):Int):FinitePrecision.Word (Packet.width q p H dt)) = _
  rw [recovered,mul_assoc]; rfl

#print axioms raw_to_target
end Paper7.DiagonalClockAudit.HistogramPostPublic
