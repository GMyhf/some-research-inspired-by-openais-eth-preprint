import CanonicalPacketReceiver
import Paper7.NativeDfsFileCallback

/-! The compact Direct evaluator returns the identical residue of the
genuine packet on the same explicitly chosen core, not its exact query
serialization and not the classically numbered frozen core. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Paper7.DiagonalCompose.ChronologicalConcrete.Packet
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open DefinitionalCNF CNFCloning PermissionDiagonalGeometry PermissionDiagonalOriginal
  PermissionDiagonalSource PermissionUniversalSoft PermissionUniversalPath
  PermissionUniversalAugmentedSize CircuitLanguages Preparation ReductionLanguages
  NativeDfsControl NativeDfsControl.Files NativeDfsActive.Direct

theorem compact_exact (q : SignedThree) (rank p H dt : Nat) (full : Bool) :
    NativeNetwork.contraction (compactWordNet (G q) (j q) (width q p H dt) full) =
      packetValue q rank p H dt full := by
  let w := width q p H dt
  rw [compactWordNet_value, weightedNetwork_value]
  cases full with
  | false =>
    change ((padScale (G q) (j q) w false * soft (formula (G q)) (mat^(q.n+2)) : Int) :
      FinitePrecision.Word w) = word (G q) (j q) w rank
    rw [child_physical q rank p H dt]
    simp only [padScale, Bool.false_eq_true, if_false, mul_assoc]
    rfl
  | true =>
    change ((padScale (G q) (j q) w true * soft (formula (G q)) (mat^(q.n+2)) : Int) :
      FinitePrecision.Word w) = PermissionDiagonalProbe.probe (G q) (j q) w
    have zero : (2 : FinitePrecision.Word w)^w = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^w))
    have nil : (2 : FinitePrecision.Word w)^(w+1) = 0 := by rw [pow_succ,zero,zero_mul]
    rw [PermissionDiagonalProbe.physical (G q) (j q) w w nil]
    simp only [padScale, if_true, mul_assoc]

theorem width_match (q : SignedThree) (p H dt : Nat) (full : Bool) :
    (exactProblem p H dt full q).g.p = width q p H dt :=
  congrArg CP131.DiagonalRaw.Header.width (same_public_header q p H dt full)

theorem compact_exact_bits (q : SignedThree) (rank p H dt : Nat) (full : Bool) :
    let h := exactProblem p H dt full q
    NativeBinary.encode h.g.p
      (NativeNetwork.contraction (compactWordNet (G q) (j q) h.g.p full)) =
    NativeBinary.encode (width q p H dt) (packetValue q rank p H dt full) := by
  change BitStream.low (exactProblem p H dt full q).g.p
    (NativeNetwork.contraction (compactWordNet (G q) (j q)
      (exactProblem p H dt full q).g.p full)).val [] = _
  rw [width_match q p H dt full, compact_exact q rank p H dt full]
  rfl

theorem actual_residue (rank p H dt : Nat) (full : Bool) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ c a C e U u : Nat, ∀ q,
      let h := exactProblem p H dt full q
      let P := U*((signedBytes q).length+1)^u
      let S := C*(h.source.length+1)^e
      let T := c*(Dispatch.peakRequest h+1)^a
      ∃ t ≤ P+1+(2^h.g.E+1)*(S+784*(h.g.V+h.g.H+1)*T),
        FileCall.Returns Z o (Fields.word (signedBytes q))
          (Fields.word (NativeBinary.encode (width q p H dt) (packetValue q rank p H dt full)))
          t (max P (S+256*T)) := by
  obtain ⟨L,l,c,a,leaf⟩ := actual_leaf p H dt full
  obtain ⟨D,d,C,e,eval⟩ := charged_ordered_value L l
  obtain ⟨F,f,U,u,front⟩ := (original_query p H dt full).returns
  refine ⟨call F f D, Preparation.slot f d,c,a,C,e,U,u,?_⟩
  intro q
  let h := exactProblem p H dt full q
  let T := c*(Dispatch.peakRequest h+1)^a
  have rows := row_law_from_geometry q p H dt full (ChronologicalWire.canonical p H dt full q)
    (ChronologicalWire.left_index q) (ChronologicalWire.right_zero q)
  obtain ⟨s,hs,reply⟩ := eval h T T (leaf q) rfl _ rows
  rw [compact_exact_bits q rank p H dt full] at reply
  obtain ⟨t,ht,start⟩ := front q
  obtain ⟨v,hv,out⟩ := FileCall.executed F f D d _ _ _ _ _ _ _ start reply
  exact ⟨v,hv.trans (Nat.add_le_add (Nat.add_le_add_right ht 1) hs),Paper7.NativeDfsControl.Files.space_mono out (max_le_max ht (Nat.le_refl _))⟩

#print axioms compact_exact
#print axioms width_match
#print axioms compact_exact_bits
#print axioms actual_residue
end Paper7.DiagonalCompose.ChronologicalConcrete.Packet





