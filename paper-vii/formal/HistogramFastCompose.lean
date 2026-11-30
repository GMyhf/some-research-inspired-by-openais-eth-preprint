import CanonicalPacketExactResidue
import Paper7.NativeDfsOriginalRate
import Paper7.NativeValueTotalFile

/-! §30.14: execute a coefficient-file query with native DFS and physically
resume on its ACTUAL entire returned jet file.  The low-precision computation
is not identified with a literal high-precision scalar call. Reconstruction
must print the original chronological packet word; the existing Lucas reader
then supplies the count on the very same timed run. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Paper7.DiagonalCompose.HistogramFastCompose
open MeasuredEdges MeasuredEdges.ChronologyPhysical
open ChronologicalConcrete ChronologicalConcrete.Packet
open DefinitionalCNF CircuitLanguages Preparation ReductionLanguages
  NativeDfsControl NativeDfsControl.Files NativeDfsActive.Direct

def targetWord (rank p H dt : Nat) (full : Bool) (q : SignedThree) : List Bool :=
  NativeBinary.encode (width q p H dt) (packetValue q rank p H dt full)

def countWord (q : SignedThree) : List Bool :=
  BitStream.low (q.n+1) (normalCount q) []

/-- File the return continuation actually receives: all low-precision jet
words followed by the original signed input, in the runtime's pair encoding.
Nothing extracted semantically from the histogram is supplied at no cost. -/
def postInput (h : SignedThree → Problem) (q : SignedThree) : List Bool :=
  pair (h q).answer (signedBytes q)

theorem exact_header (p H dt : Nat) (full : Bool) :
    Prints signedBytes (fun q => (headerFor q p H dt full).bytes) := by
  let graph := fun q => (exactProblem p H dt full q).source
  let hdr₀ := fun q => (ChronologicalCount.header (concrete q) q.n
    (exactProblem p H dt full q).g.p full).bytes
  have printed := (actual_handoff p H dt full).then_ (snd_ graph hdr₀)
  exact printed.congr (fun q => congrArg
    (fun w => (ChronologicalCount.header (concrete q) q.n w full).bytes)
    (width_match q p H dt full))

/-- Genuine ordinary postprocessing of the actual returned coefficient file.
The exact high-width packet is reconstructed before the Lucas computation. -/
theorem continuation (h : SignedThree → Problem)
    (rank p H dt : Nat) (full : Bool) (calculated : SignedThree → List Bool)
    (post : Computes (postInput h) calculated)
    (word_eq : ∀ q, calculated q = targetWord rank p H dt full q) :
    Computes (postInput h) countWord := by
  classical
  let a := fun q => headerFor q p H dt full
  let x := fun q => packetValue q rank p H dt full
  let hist := fun q => (h q).answer
  let mid := fun q => pair (NativeBinary.encode (a q).p (x q)) (a q).bytes
  have high : Computes (postInput h) (fun q => NativeBinary.encode (a q).p (x q)) :=
    post.congr word_eq
  have hdr : Prints (postInput h) (fun q => (a q).bytes) :=
    (snd_ hist signedBytes).then_ (exact_header p H dt full)
  have frame : Prints mid (fun q => Fields.bits ((a q).arg (x q))) := assemble_pair a x
  obtain ⟨R,r,f,B,b,run_,reads⟩ := PermissionLucasPort.ordinary
  have decoded : Prints mid (fun q => Fields.bits (f ((a q).arg (x q)))) :=
    Prints.raw frame run_ (fun _ => rfl)
  exact ((high.both hdr.computes).then_ decoded.computes).congr
    (fun q => reads_packet q rank p H dt full f reads)

/-- The polynomial overhead for the continuation depends on the actual
length of the native return; no `2^E` or exponential output-file allowance
is hidden in this size. -/
theorem answer_bytes (h : Problem) : h.answer.length = h.g.ell*h.g.p := by
  rw [Problem.answer,PermissionCoordinateInput.bytes]

/-- Time and space of one composite ordinary machine. The contraction
clock retains the native schedule `s,delta`, and its precision factor
is the width of the query actually run, not final packet precision. -/
def CountedRun (h : SignedThree → Problem) (T W : SignedThree → Nat) : Prop :=
  ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A e K B b : Nat, ∀ q,
    let P := A*((h q).source.length+1)^e
    let Q := B*((signedBytes q).length+(h q).g.ell*(h q).g.p+1)^b
    ∃ t : Nat, (t : ℝ) ≤ (Q : ℝ) +
      (P : ℝ) * (T q+1 : Nat) * NativeDfsActive.Rate.gain K (h q).g.s (h q).g.delta ∧
      FileCall.Returns Z z (Fields.word (signedBytes q)) (Fields.word (countWord q))
        t (Q+(P+4096*W q))

theorem histogram_recursive_clock (h : SignedThree → Problem) (rank p H dt : Nat) (full : Bool)
    (D : Decider) (d : Fin D.k) (T W : SignedThree → Nat) (C c : Nat)
    (writer : Prints signedBytes (fun q => (h q).source))
    (root : ∀ q, NativeDfsActive.History.RootBounds (h q).g C)
    (cap : ∀ q, (h q).g.p ≤ c*((h q).g.s+1))
    (localRun : ∀ q, (h q).valid D d (T q) (W q))
    (calculated : SignedThree → List Bool) (post : Computes (postInput h) calculated)
    (word_eq : ∀ q, calculated q = targetWord rank p H dt full q) :
    CountedRun h T W := by
  obtain ⟨S,o,A,e,K,go⟩ := NativeDfsActive.History.timed D d C c
  have post_ := continuation h rank p H dt full calculated post word_eq
  obtain ⟨Z,z,B,b,finish⟩ := callback writer (NativeValueOracle.Capped.totalize post_) S o
  refine ⟨Z,z,A,e,K,B,b,?_⟩
  intro q
  let P := A*((h q).source.length+1)^e
  let Q := B*((signedBytes q).length+(h q).g.ell*(h q).g.p+1)^b
  obtain ⟨u,hu,measured⟩ := go (h q) (T q) (W q) (root q) (cap q) (localRun q)
  obtain ⟨t,ht,result⟩ := finish q u (P+4096*W q) measured
  rw [answer_bytes] at ht result
  have ht' : t ≤ Q+u := ht
  have realPaid : (t:ℝ) ≤ (Q:ℝ)+(u:ℝ) := by exact_mod_cast ht'
  exact ⟨t,realPaid.trans (add_le_add_left hu _),result⟩

#print axioms continuation
#print axioms answer_bytes
#print axioms histogram_recursive_clock
end Paper7.DiagonalCompose.HistogramFastCompose
