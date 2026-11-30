import DiagonalCount
import CP131.DiagonalReplyClock

/-! Tie the delivered exact byte representation and return theorem to the
ordinary callback adapter. The evaluated reply is never initial input. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Paper7.DiagonalCompose
open CircuitLanguages Preparation ReductionLanguages
open DefinitionalCNF
open NativeDfsControl
open scoped Classical
attribute [local instance] Classical.propDecidable

theorem package_reply_matches {n : Nat} (F : CNF (Fin n))
    (r p H dt : Nat) (full : Bool) :
    CP131.DiagonalRaw.returned F r p H dt full =
      NativeBinary.encode (diagonalHeader F p H dt full).p (diagonalWord F r p H dt full)  := by
  let encodeAt (m : Nat) :=
    let G := CNFCloning.encode F
    let w := PermissionDiagonalSource.sourceWidth G (m+1) p H dt
    NativeBinary.encode w (if full then PermissionDiagonalProbe.probe G (m+1) w
      else PermissionDiagonalOriginal.word G (m+1) w r)
  change encodeAt n = encodeAt (Fintype.card (Fin n))
  rw [Fintype.card_fin]

theorem package_reader_matches {n : Nat} (F : CNF (Fin n))
    (r p H dt : Nat) (full : Bool) :
    CP131.DiagonalRaw.receiverInput F r p H dt full =
      (diagonalHeader F p H dt full).arg (diagonalWord F r p H dt full) := by
  let inputAt (m : Nat) :=
    let G := CNFCloning.encode F
    let j := m+1
    let w := PermissionDiagonalSource.sourceWidth G j p H dt
    let b3 := if full then PermissionDiagonalProbe.exterior G j w +
      PermissionDiagonalOriginal.b₃ G j w else PermissionDiagonalOriginal.b₃ G j w
    PermissionLucasPort.input w (m+2) (PermissionDiagonalOriginal.k₀ G j) b3
      (PermissionDiagonalOriginal.b₅ G j) 0 (PermissionUniversalAugmentedSize.old G) m
      (if full then PermissionDiagonalProbe.probe G j w else PermissionDiagonalOriginal.word G j w r)
  change inputAt n = inputAt (Fintype.card (Fin n))
  rw [Fintype.card_fin]

theorem package_count_matches {n : Nat} (F : CNF (Fin n)) :
    CP131.DiagonalRaw.output F = Fields.word (diagonalCountBits F) := by
  simp only [CP131.DiagonalRaw.output, diagonalCountBits, Fintype.card_fin]

/-- Conversion preserves the actual run witness; a time cap also bounds
head travel when no sharper space certificate was proved. -/
theorem returns_of_at (D : Decider) (o : Fin D.k) (x y : Input) (T : Nat)
    (run_ : Decoder.At D o x y T) :
    ∃t ≤ T, FileCall.Returns D o x y t t := by
  obtain ⟨t,ht,body⟩ := run_
  exact ⟨t,ht,FileCall.from_clock D o x y t body⟩

#print axioms package_reply_matches
#print axioms package_reader_matches
#print axioms package_count_matches
#print axioms returns_of_at
end Paper7.DiagonalCompose
