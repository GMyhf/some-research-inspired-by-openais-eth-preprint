import ChronologicalEndToEndCloseout
import Paper7.AlgebraPermissionDiagonalProbeRead

/-! Instantiation on the genuine §30.14 packet layout of an explicitly
ordered core. This file does not name the old frozen clone's scalar and
does not assert a physical packet sender or a machine clock. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete.Packet
open Paper7.DiagonalCompose.MeasuredEdges
open DefinitionalCNF CNFCloning PermissionDiagonalGeometry PermissionDiagonalOriginal
  PermissionDiagonalSource PermissionUniversalSoft PermissionUniversalPath PermissionUniversalAugmentedSize

abbrev G (q : SignedThree) := concrete q
abbrev j (q : SignedThree) := q.n+1
abbrev width (q : SignedThree) (p H dt : Nat) := sourceWidth (G q) (j q) p H dt

theorem child_count (q : SignedThree) (rank p H dt : Nat) :
    let w := width q p H dt
    PermissionUniversalPathRead.read w (q.n+2) (k₀ (G q) (j q)) (b₃ (G q) (j q) w)
      (b₅ (G q) (j q)) 0 (Fintype.card (Position (G q))) (word (G q) (j q) w rank) =
      normalCount q := by
  exact recovers (G q) (j q) _ rank q.n (normalCount q) (every_copy_used q)
    (actual_models q) (count_bound q) (by change q.n+2 <= q.n+2; exact Nat.le_refl _) (precision (G q) (j q) p H dt)

theorem child_physical (q : SignedThree) (rank p H dt : Nat) :
    let w := width q p H dt
    word (G q) (j q) w rank =
      (((PermissionUniversalPathRead.padding (b₃ (G q) (j q) w) (b₅ (G q) (j q)) 0 : Nat) : Int) *
        ((2 : Int)^(k₀ (G q) (j q)) * soft (formula (G q)) (mat^(q.n+2))) : Int) :=
  physical (G q) (j q) _ rank

theorem probe_count (q : SignedThree) (p H dt : Nat) :
    let w := width q p H dt
    PermissionUniversalPathRead.read w (q.n+2) (k₀ (G q) (j q))
      (PermissionDiagonalProbe.exterior (G q) (j q) w + b₃ (G q) (j q) w)
      (b₅ (G q) (j q)) 0 (Fintype.card (Position (G q)))
      (PermissionDiagonalProbe.probe (G q) (j q) w) = normalCount q := by
  let w := width q p H dt
  change PermissionUniversalPathRead.read w (q.n+2) _ _ _ 0 _
    (PermissionDiagonalProbe.probe (G q) (j q) w) = _
  have zero : (2 : FinitePrecision.Word w)^w = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_self (2^w))
  have nil : (2 : FinitePrecision.Word w)^(w+1) = 0 := by rw [pow_succ,zero,zero_mul]
  rw [PermissionDiagonalProbe.physical (G q) (j q) w w nil]
  have b := budget (G q) (j q)
  exact PermissionUniversalPathRead.original (formula (G q)) q.n (j q)
    (k₀ (G q) (j q)) (PermissionDiagonalProbe.exterior (G q) (j q) w + b₃ (G q) (j q) w)
    (b₅ (G q) (j q)) 0 (mass_ (G q) (j q)) w _
    (PermissionUniversalFormula.boolean_rows (G q) (every_copy_used q))
    (by rw [PermissionUniversalFormula.models]; exact congrArg (fun x : Nat => (x : Int)) (actual_models q))
    (count_bound q) (by change q.n+2 <= q.n+2; exact Nat.le_refl _) b.1 b.2
    (by unfold mass_ PermissionUniversalSchedule.mass; positivity)
    (precision (G q) (j q) p H dt)

#print axioms child_count
#print axioms child_physical
#print axioms probe_count
end Paper7.DiagonalCompose.ChronologicalConcrete.Packet


