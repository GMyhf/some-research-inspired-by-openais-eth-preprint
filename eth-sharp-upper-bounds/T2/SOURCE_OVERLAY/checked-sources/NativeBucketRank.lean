import NativeBucketEnvelope
import NativeBlockDecode

noncomputable section
namespace SharpETH.Compact.NativeBucket.Width
open Paper7 NativeDfsControl.Files
open ReductionLanguages CircuitLanguages.Preparation

/-- A physically sized rank word from the compact edge wires, with a legal
    degree. These are shape obligations on input bytes, not supplied masks or
    decoded choice data. Padded rank values can still be invalid. -/
structure Ranked where
  s : Selection
  wire : List Bool
  legalDegree : s.d ≤ s.b.Ngh
  measuredWidth : wire.length=s.width

def Ranked.src (a : Ranked) := pair a.s.src a.wire
def Ranked.temp (a : Ranked) := pair a.s.out a.wire
def Ranked.decode (a : Ranked) : NativeBlockDecode.Job :=
  ⟨a.s.b.Ngh,a.s.d,a.wire,a.legalDegree,a.measuredWidth⟩
def Ranked.out (a : Ranked) := pair a.decode.answer a.s.b.out

/-- The actual rank decoder is charged in the same run, generated Pascal bank
    included. Returned selected flags remain relative to one original ordered
    bucket for subsequent paired endpoint projection. -/
theorem actual_ranked : Computes Ranked.src Ranked.out := by
  let r := copy Ranked.src
  have packet : Computes Ranked.src Ranked.temp :=
    (r.first.computes.then_ (actual_envelope.reindex Ranked.s)).both r.second.computes
  let q := copy Ranked.temp
  have N : Prints Ranked.temp (fun a=>tally a.s.b.Ngh) := q.first.second.second.second.first
  have D : Prints Ranked.temp (fun a=>tally a.s.d) := q.first.second.first
  have B := N.computes.then_ (ActualPascal.produces.reindex (fun a : Ranked=>a.s.b.Ngh))
  have input : Computes Ranked.temp (NativeBlockDecode.Job.source ∘ Ranked.decode) :=
    N.successor.computes.both (B.both (D.both q.second).computes)
  have out_ := input.then_ (NativeBlockDecode.decoded.reindex Ranked.decode)
  exact packet.then_ (out_.both q.first.second.second.second.computes)

#print axioms actual_ranked
end SharpETH.Compact.NativeBucket.Width