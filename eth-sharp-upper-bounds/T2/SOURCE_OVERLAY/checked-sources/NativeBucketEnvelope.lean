import NativeBucketWidth
import CompactWires

namespace SharpETH.Compact.NativeBucket.Width
open Paper7 NativeBinary NativeDfsControl.Files
open ReductionLanguages CircuitLanguages.Preparation
open ActualTrack

/-- The scheduler chooses the block pair and degree, not its incidence count,
    binomial, wire width, or mask order. -/
structure Selection where
  b : NativeBucket.Job
  d : Nat

def Selection.src (s : Selection) := pair (tally s.d) s.b.raw
def Selection.count (s : Selection) := s.b.Ngh.choose s.d
def Selection.width (s : Selection) := Nat.clog 2 s.count
def Selection.word (s : Selection) :=
  WidthInput.mk (s.b.Ngh+1) (PascalFrame.digit s.b.Ngh s.b.Ngh s.d)

/-- Reuse the original row-major masks, including empty rows, without reordering. -/
def Selection.out (s : Selection) := pair (tally s.width)
  (pair (tally s.d) (pair (encode (s.b.Ngh+1) s.word.x) s.b.out))

theorem width_bound (s : Selection) : s.width ≤ s.b.Ngh :=
  wires_le_incidence _ _

theorem width_exact (s : Selection) : Nat.clog 2 s.word.x.val=s.width := by
  exact congrArg (Nat.clog 2) (PascalFrame.digit_val _ _ _ le_rfl)

theorem actual_envelope : Computes Selection.src Selection.out := by
  let a := copy Selection.src
  have B : Computes Selection.src (fun s=>s.b.out) :=
    a.second.computes.then_ (NativeBucket.actual_bucket.reindex Selection.b)
  let F := fun s : Selection=>pair (tally s.d) s.b.out
  have prep : Computes Selection.src F := a.first.computes.both B
  let p := copy F
  let j : Selection → ActualPascal.Site := fun s=>((s.b.Ngh,s.b.Ngh),s.d)
  have pascal : Prints F (fun s=>(ActualPascal.Site.src (j s))) :=
    (p.second.first.both p.second.first).both p.first
  have digit := pascal.then_ (ActualPascal.operand.reindex j)
  have width_input : Prints F (fun s=>s.word.src) := p.second.first.successor.both digit
  have wide : Computes F (fun s=>tally s.width) :=
    (width_input.computes.then_ (width_computes.reindex Selection.word)).congr
      (fun s=>congrArg tally (width_exact s))
  exact prep.then_ (wide.both (p.first.both (digit.both p.second)).computes)

/-- The same numerical width as the raw physical port decoder. Invalid padded
    ranks remain rejected, even for a zero-width bucket with no choices. -/
theorem rejected (s : Selection) (bits : List Bool) :
    ChoiceWord.decodePorts s.b.Ngh s.d bits=none ↔
      bits.length≠s.width ∨ s.count≤lowNum bits :=
  ChoiceWord.rejected_ports_iff _ _ _

#print axioms width_bound
#print axioms width_exact
#print axioms actual_envelope
#print axioms rejected
end SharpETH.Compact.NativeBucket.Width