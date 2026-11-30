import Paper7.WordSimulationPrimitives
import Paper7.SharedCircuit

/-! Literal extraction at decreasing precision, gate-preserving use of shared
Boolean circuits in a word, and Horner packing at the requested output width. -/

namespace Paper7.WordSimulation.Encoding

open Paper7.SharedCircuit

/-- Canonically reduce to one bit, lift back to the current width, subtract,
and exactly halve the nonwrapping even difference into the next width. -/
def lowWord (u : BitVec (w+1)) : BitVec 1 := u.setWidth 1

def liftedLow (u : BitVec (w+1)) : BitVec (w+1) := (lowWord u).setWidth (w+1)

def dropBit (u : BitVec (w+1)) : BitVec w := BitVec.ofNat w ((u-liftedLow u).toNat/2)

theorem lowWord_value (u : BitVec (w+1)) : (lowWord u).toNat = u.toNat%2 := by
  simp only [lowWord, BitVec.toNat_setWidth, pow_one]

theorem liftedLow_value (u : BitVec (w+1)) : (liftedLow u).toNat = u.toNat%2 := by
  rw [liftedLow, BitVec.toNat_setWidth, lowWord_value, Nat.mod_eq_of_lt]
  have hh := Nat.one_le_two_pow (n := w)
  rw [pow_succ]
  omega

theorem even_difference (u : BitVec (w+1)) :
    (u-liftedLow u).toNat = 2*(u.toNat/2) := by
  have h : ¬ u.usubOverflow (liftedLow u) := by
    simp only [BitVec.usubOverflow, decide_eq_true_eq, Nat.not_lt, liftedLow_value]
    omega
  rw [BitVec.toNat_sub_of_not_usubOverflow h, liftedLow_value]
  omega

theorem dropBit_value (u : BitVec (w+1)) : (dropBit u).toNat = u.toNat/2 := by
  rw [dropBit, BitVec.toNat_ofNat, even_difference, Nat.mul_div_right _ (by decide : 0<2),
    Nat.mod_eq_of_lt]
  have hh := u.isLt
  rw [pow_succ] at hh
  omega

def unpack : {w : ℕ} → BitVec w → Word w
  | 0, _ => Fin.elim0
  | _+1, u => Fin.cases ((lowWord u).getLsbD 0) (unpack (dropBit u))

theorem unpack_correct (u : BitVec w) : unpack u = bits u := by
  induction w with
  | zero => exact funext (fun j => Fin.elim0 j)
  | succ w ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (u.setWidth 1).getLsbD 0 = u.getLsbD 0
      rw [BitVec.getLsbD_setWidth]; rfl
    · change unpack (dropBit u) j = u.getLsbD j.succ.val
      rw [ih]
      change (dropBit u).toNat.testBit j.val = u.toNat.testBit (j.val+1)
      rw [dropBit_value, ← Nat.testBit_div_two_pow (n := 1)]

/-- Process higher digits first, with fixed-width doubling and addition. -/
def packAt (k : ℕ) : {w : ℕ} → Word w → BitVec k
  | 0, _ => 0
  | _+1, x => 2*packAt k (fun i => x i.succ) + bit (x 0)

theorem bitWord_cons_value (x : Word (w+1)) :
    (bitWord x).toNat = (bitWord (fun i : Fin w => x i.succ)).toNat*2+(x 0).toNat := by
  simp only [bitWord, BitVec.toNat_cast]
  rw [List.ofFn_succ (f := x)]
  exact BitVec.toNat_concat _ _

theorem packAt_correct (k : ℕ) (x : Word w) : packAt k x = ((bitWord x).toNat : BitVec k) := by
  induction w with
  | zero =>
    have hz := (bitWord x).isLt
    have he : (bitWord x).toNat = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hz
    rw [he, Nat.cast_zero]
    rfl
  | succ w ih =>
    rw [packAt, ih, bitWord_cons_value, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    congr 1
    cases x 0 <;> rfl

theorem pack_own_width (x : Word w) : packAt w x = bitWord x := by
  rw [packAt_correct]
  simp [BitVec.natCast_eq_ofNat]

/-- Run a genuinely shared word program for the Boolean gates, after extracting
all physical input words, then pack its named output bits. The arithmetic body
uses at most twice as many word instructions as the source NAND DAG. -/
theorem packed_circuit_simulation {m p n k : ℕ}
    (c : Program (BoolGate (Fin m × Fin p)) n) (outs : Fin k → Fin n) :
    ∃ (g : ℕ) (body : Program (ArithGate (Fin m × Fin p) (BitVec 1)) g) (wire : Fin n → Fin g),
      g ≤ 2*n ∧ ∀ input : Fin m → BitVec p,
        let x := fun j : Fin m × Fin p => unpack (input j.1) j.2
        let result := body.values (bit ∘ x)
        packAt k (fun j => (result (wire (outs j))).getLsbD 0) =
          bitWord (fun j => c.run (BoolGate.interpret (fun t => bits (input t.1) t.2)) (outs j)) := by
  obtain ⟨g, body, wire, hg, h⟩ := boolean_simulation (R := BitVec 1) c
  refine ⟨g, body, wire, hg, ?_⟩
  intro input
  dsimp only
  rw [pack_own_width]
  apply congrArg bitWord
  funext j
  rw [h]
  simp only [unpack_correct]
  cases c.run (BoolGate.interpret (fun t => bits (input t.1) t.2)) (outs j) <;> decide

end Paper7.WordSimulation.Encoding

#print axioms Paper7.WordSimulation.Encoding.even_difference
#print axioms Paper7.WordSimulation.Encoding.dropBit_value
#print axioms Paper7.WordSimulation.Encoding.unpack_correct
#print axioms Paper7.WordSimulation.Encoding.packAt_correct
#print axioms Paper7.WordSimulation.Encoding.packed_circuit_simulation
