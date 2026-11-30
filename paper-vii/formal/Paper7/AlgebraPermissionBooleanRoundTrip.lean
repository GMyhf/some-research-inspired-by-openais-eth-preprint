import Paper7.AlgebraPermissionEncoderCircuit
import Paper7.AlgebraPermissionBooleanSuffix

/-! The entire relaxed physical interface, including the ownership-local
encoder, one numerical group product, legal decoder and a supplied Boolean
program, is a single finite Boolean circuit with a printed size bound. -/

namespace Paper7.PermissionBooleanRoundTrip

open SharedCircuit WordSimulation PermissionDecoderCircuit PermissionBlockCircuit
open PermissionBudget (blocks)
open BinaryPanel (enc gateBudget)

variable {I : Type} [Fintype I] {p q u w g : ℕ}

omit [Fintype I] in
def circuit (hu : 0 < u) (hw : 0 < w) (room : p+width u w (blocks p u) ≤ q)
    (index : I ≃ Fin p) (owner : I → Fin 64) (prg : Program (BoolGate I) g)
    (out : Fin w → Option (Fin g)) : Block I (Fin w) :=
  .seq (PermissionEncoderCircuit.encode index owner q) (PermissionBooleanSuffix.packed hu hw room index prg out)

def encoderCost (p q : ℕ) := q+64*((2*q+p*(q+gateBudget q)+gateBudget q)+gateBudget q)

omit [Fintype I] in
theorem cost (hu : 0 < u) (hw : 0 < w) (room : p+width u w (blocks p u) ≤ q)
    (index : I ≃ Fin p) (owner : I → Fin 64) (prg : Program (BoolGate I) g) (out : Fin w → Option (Fin g)) :
    (circuit hu hw room index owner prg out).gates ≤ encoderCost p q +
      (q+gateBudget q+blocks p u*price u q+(g+1)) :=
  Nat.add_le_add (PermissionEncoderCircuit.encode_cost ..) (PermissionBooleanSuffix.packed_cost ..)

theorem run (hu : 0 < u) (hw : 0 < w) (hp : 0 < p) (full : 2*p ≤ q) (room : p+width u w (blocks p u) ≤ q)
    (index : I ≃ Fin p) (owner : I → Fin 64) (prg : Program (BoolGate I) g) (out : Fin w → Option (Fin g))
    (x : I → Bool) (j : Fin w) : (circuit hu hw room index owner prg out).run x j =
      (out j).elim false (prg.run (BoolGate.interpret x)) := by
  change (PermissionBooleanSuffix.packed ..).run ((PermissionEncoderCircuit.encode index owner q).run x) j = _
  rw [PermissionEncoderCircuit.encode_run]
  exact PermissionBooleanSuffix.packed_run hu hw hp full room index owner prg out x j

variable {N : ℕ} {S R : Type} [CommRing S] [CommRing R]
  (root : Fin N) (seed : TwoPrinted.Pins N → Bool)

set_option exponentiation.threshold 5000 in
theorem original (large : 200000 ≤ Nat.clog 2 N) (hN : 2 ≤ N)
    (G : NativeShadow.Frozen S (PermissionBudget.Net (R := R) root seed))
    (A : G.a=2*G.u) (U : G.u=PermissionSchedule.appendixDepth (PermissionSchedule.size root seed))
    (t : G.Point) (index : TwoPrinted.Ports N ≃ Fin (PermissionBudget.width N (PhysicalCells.printedK N)))
    (prg : Program (BoolGate (TwoPrinted.Ports N)) g)
    (out : Fin (PermissionSchedule.n root+1) → Option (Fin g)) :
    let s := PermissionSchedule.size root seed
    let p := PermissionBudget.width N (PhysicalCells.printedK N)
    let w := PermissionSchedule.n root+1
    let q := G.index (PermissionSchedule.n root) t+1
    let own := PermissionBudget.owner root seed G t
    ∃ room : p+width G.u w (blocks p G.u) ≤ q,
      (circuit G.hu (Nat.succ_pos _) room index own prg out).gates ≤
        encoderCost s (PermissionPhysicalCost.maxWidth s) + PermissionPhysicalCost.polynomial s + (g+1) ∧
      ∀ x j, (circuit G.hu (Nat.succ_pos _) room index own prg out).run x j = (out j).elim false (prg.run (BoolGate.interpret x)) := by
  let s := PermissionSchedule.size root seed
  let w := PermissionSchedule.n root+1
  let p := PermissionBudget.width N (PhysicalCells.printedK N)
  let q := G.index (PermissionSchedule.n root) t+1
  let own := PermissionBudget.owner root seed G t
  have K := PrintedWidths.positive_copies N
  obtain ⟨room,_⟩ := PermissionPhysicalDecoder.original root seed hN K G A.ge t index
  have core := PermissionPhysicalCost.printed root seed large hN G A U t
  change q ≤ PermissionPhysicalCost.maxWidth s ∧ _ ∧ q+gateBudget q+blocks p G.u*price G.u q ≤ PermissionPhysicalCost.polynomial s ∧ _ at core
  have pin := (PermissionPacking.original_size root seed).1
  change 3*p ≤ PermissionSchedule.n root at pin
  have ps : p ≤ s := (by omega : p ≤ PermissionSchedule.n root).trans (Nat.le_add_right _ _)
  have P : 0 < p := by
    change 0 < PhysicalCells.P (N := N) (K := PhysicalCells.printedK N)
    rw [PhysicalCells.pin_dimension,PhysicalCells.edge_dimension]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) K
  have full : 2*p ≤ q := by
    have budget := PermissionBudget.room root seed G A.ge t
    change 2*p ≤ w ∧ w+_ ≤ q at budget; omega
  have qmax := core.1
  have Gmax : gateBudget q ≤ gateBudget (PermissionPhysicalCost.maxWidth s) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : q+1≤PermissionPhysicalCost.maxWidth s+1) _)
  have encBudget : encoderCost p q ≤ encoderCost s (PermissionPhysicalCost.maxWidth s) := by unfold encoderCost; gcongr
  refine ⟨room,?_,run G.hu (Nat.succ_pos _) P full room index own prg out⟩
  exact (cost G.hu (Nat.succ_pos _) room index own prg out).trans
    ((Nat.add_le_add encBudget (Nat.add_le_add_right core.2.2.1 _)).trans_eq (Nat.add_assoc ..).symm)

#print axioms cost
#print axioms run
#print axioms original

end Paper7.PermissionBooleanRoundTrip
