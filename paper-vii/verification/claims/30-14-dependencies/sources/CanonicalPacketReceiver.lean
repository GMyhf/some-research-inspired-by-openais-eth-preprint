import CanonicalPacketBound

/-! Original packet semantics on the chosen canonical clone, linked
to the actual Lucas reader and charged ordinary calls. -/
noncomputable section
set_option maxHeartbeats 1400000
namespace Paper7.DiagonalCompose.ChronologicalConcrete.Packet
open Paper7.DiagonalCompose.MeasuredEdges
open DefinitionalCNF CNFCloning PermissionDiagonalGeometry PermissionDiagonalOriginal
  PermissionDiagonalSource PermissionUniversalSoft PermissionUniversalPath
  PermissionUniversalAugmentedSize CircuitLanguages Preparation ReductionLanguages
  NativeDfsControl NativeDfsControl.Files

def headerFor (q : SignedThree) (p H dt : Nat) (full : Bool) : Header :=
  ChronologicalCount.header (G q) q.n (width q p H dt) full

def packetValue (q : SignedThree) (rank p H dt : Nat) (full : Bool) :
    FinitePrecision.Word (headerFor q p H dt full).p :=
  if full then PermissionDiagonalProbe.probe (G q) (j q) (width q p H dt)
  else word (G q) (j q) (width q p H dt) rank

theorem reads_packet (q : SignedThree) (rank p H dt : Nat) (full : Bool)
    (f : Input → Input) (uses : PermissionLucasPort.Reads f) :
    Fields.bits (f ((headerFor q p H dt full).arg (packetValue q rank p H dt full))) =
      BitStream.low (q.n+1) (normalCount q) [] := by
  let w := width q p H dt
  let y := soft (formula (G q)) (mat^(q.n+2))
  have size := precision (G q) (j q) p H dt
  have paid := budget (G q) (j q)
  have row := PermissionUniversalFormula.boolean_rows (G q) (every_copy_used q)
  have pos : 0 < mass_ (G q) (j q) := by unfold mass_ PermissionUniversalSchedule.mass; positivity
  have fit := PermissionUniversalPathHeight.fits (j q) (k₀ (G q) (j q))
    (mass_ (G q) (j q)) w (formula (G q)) row paid.1 paid.2 pos size
  have wpos : 0<w := lt_of_le_of_lt (Nat.zero_le _) size
  cases full with
  | false =>
    change Fields.bits (f (PermissionLucasPort.input w (q.n+2)
      (k₀ (G q) (j q)) (b₃ (G q) (j q) w) (b₅ (G q) (j q)) 0
      (Fintype.card (Position (G q))) q.n (word (G q) (j q) w rank))) = _
    have run := uses w (q.n+2) (k₀ (G q) (j q)) (b₃ (G q) (j q) w) (b₅ (G q) (j q))
      0 (Fintype.card (Position (G q))) q.n (word (G q) (j q) w rank)
      y wpos le_rfl fit (child_physical q rank p H dt)
    exact run.trans (congrArg (fun z : Nat => BitStream.low (q.n+1) z []) (child_count q rank p H dt))
  | true =>
    change Fields.bits (f (PermissionLucasPort.input w (q.n+2) (k₀ (G q) (j q))
      (PermissionDiagonalProbe.exterior (G q) (j q) w+b₃ (G q) (j q) w)
      (b₅ (G q) (j q)) 0 (Fintype.card (Position (G q))) q.n
      (PermissionDiagonalProbe.probe (G q) (j q) w))) = _
    have zero : (2 : FinitePrecision.Word w)^w = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w)
    have nil : (2 : FinitePrecision.Word w)^(w+1) = 0 := by rw [pow_succ,zero,zero_mul]
    have run := uses w (q.n+2) (k₀ (G q) (j q))
      (PermissionDiagonalProbe.exterior (G q) (j q) w+b₃ (G q) (j q) w)
      (b₅ (G q) (j q)) 0 (Fintype.card (Position (G q))) q.n
      (PermissionDiagonalProbe.probe (G q) (j q) w) y wpos le_rfl fit
      (PermissionDiagonalProbe.physical (G q) (j q) w w nil)
    exact run.trans (congrArg (fun z : Nat => BitStream.low (q.n+1) z []) (probe_count q p H dt))

theorem packet_clock (rank p H dt : Nat) (full : Bool) (query : SignedThree → List Bool)
    (D : Decider) (o : Fin D.k) (T W : SignedThree → Nat)
    (front : Prints signedBytes (fun q=>pair (query q) (headerFor q p H dt full).bytes))
    (eval : ∀ q, FileCall.Returns D o (Fields.word (query q))
      (Fields.word (NativeBinary.encode (width q p H dt) (packetValue q rank p H dt full)))
      (T q) (W q)) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ C e B b : Nat, ∀ q,
      let P := C*((signedBytes q).length+1)^e
      let Q := B*((pair (query q) (headerFor q p H dt full).bytes).length+width q p H dt+1)^b
      ∃ t ≤ P+1+Q+T q, FileCall.Returns Z z (Fields.word (signedBytes q))
        (Fields.word (BitStream.low (q.n+1) (normalCount q) [])) t (max P (Q+W q)) := by
  let a := fun q=>headerFor q p H dt full
  let x := fun q=>packetValue q rank p H dt full
  let out := fun q=>BitStream.low (q.n+1) (normalCount q) []
  obtain ⟨Z,z,C,e,B,b,run⟩ := from_joint_frontend signedBytes query out a x front D o
  refine ⟨Z,z,C,e,B,b,?_⟩
  intro q
  have h := run q (T q) (W q) (eval q)
    (fun f reads=>reads_packet q rank p H dt full f reads)
  have len : (NativeBinary.encode (a q).p (x q)).length=width q p H dt := NativeBinary.encode_length _
  simpa only [len] using h

#print axioms reads_packet
#print axioms packet_clock
end Paper7.DiagonalCompose.ChronologicalConcrete.Packet
