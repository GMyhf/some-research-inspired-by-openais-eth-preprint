import Paper7.NewtonDenseFactorial
import Paper7.WordSimulationInverse

/-! Binary realization of the P1 odd-part inverse. It takes the actual
residue bits, keeps its accumulator as a shared wire and performs exactly
the logarithmic number of Newton rounds. -/

namespace Paper7.DenseNewton

open Paper7.FinitePrecision

def binaryInverse (K : ℕ) (u : Word K) : Word K :=
  let a := BitVec.ofNat K u.val
  let circuit := WordSimulation.inverseCircuit K (Nat.clog 2 K)
  let answer := WordSimulation.bitWord (circuit.run (WordSimulation.bits a))
  (answer.toNat : Word K)

theorem binaryInverse_correct (K u : ℕ) (hu : Odd u) :
    (u : Word K) * binaryInverse K (u : Word K) = 1 := by
  by_cases zero : K=0
  · subst K
    exact @Subsingleton.elim (Word 0) ((ZMod.subsingleton_iff).mpr rfl) _ _
  let a := BitVec.ofNat K ((u : Word K).val)
  have valA : a.toNat = u % 2^K := by simp [a, ZMod.val_natCast]
  have dvd : 2 ∣ 2^K := dvd_pow_self _ zero
  have parity : a.toNat%2=1 := by rw [valA, Nat.mod_mod_of_dvd _ dvd, Nat.odd_iff.mp hu]
  let out := WordSimulation.bitWord
    ((WordSimulation.inverseCircuit K (Nat.clog 2 K)).run (WordSimulation.bits a))
  have eq : a*out=1 := by
    dsimp only [out]
    rw [WordSimulation.inverseCircuit_correct, WordSimulation.bitWord_bits, WordSimulation.bitWord_bits]
    exact WordSimulation.odd_newton_inverse a parity
  change (u : Word K)*(out.toNat : Word K)=1
  have natEq := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_mul, valA] at natEq
  rw [← Nat.cast_mul, ← Nat.cast_one (R:=Word K)]
  apply (ZMod.natCast_eq_natCast_iff' ..).mpr
  simpa only [Nat.mod_mul_mod] using natEq

theorem binaryInverse_gates (K : ℕ) :
    (WordSimulation.inverseCircuit K (Nat.clog 2 K)).gates ≤
      2 + Nat.clog 2 K * (80*(K+1)^2) :=
  WordSimulation.inverseCircuit_cost .. 

/-- Divide the canonical target word by the accessible power of two,
then multiply by the inverse of the stored odd factorial part. -/
def coefficient (f : Factor K) (z : Word K) : Word K :=
  (z.val / 2^(min f.twos K) : ℕ) * binaryInverse K f.unit

theorem coefficient_correct {d : ℕ} (f : Factor K) (hd : Represents f d)
    (z : Word K) (soluble : ∃ b : Word K, (d : Word K)*b=z) :
    (d : Word K)*coefficient f z = z := by
  obtain ⟨u, odd, fac, unit⟩ := hd
  obtain ⟨b, hb⟩ := soluble
  have castB : ((d*b.val : ℕ) : Word K) = (z.val : Word K) := by simpa using hb
  have congr := (ZMod.natCast_eq_natCast_iff ..).mp castB
  let e := min f.twos K
  have dt : 2^e ∣ d := by rw [fac]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.min_le_left ..)) _
  have dz : 2^e ∣ z.val := by
    have small := congr.of_dvd (pow_dvd_pow 2 (show e≤K from Nat.min_le_right ..))
    change d*b.val % 2^e = z.val % 2^e at small
    exact (Nat.dvd_iff_mod_eq_zero).mpr (Eq.trans small.symm (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dt _)))
  by_cases h : f.twos≤K
  · have hi := binaryInverse_correct K u odd
    have de : (2^f.twos)*(z.val/2^f.twos)=z.val := by
      exact Nat.mul_div_cancel' (by simpa [e, Nat.min_eq_left h] using dz)
    rw [coefficient, Nat.min_eq_left h, fac, unit]
    push_cast
    calc
      _ = ((2:Word K)^f.twos * (z.val/2^f.twos : ℕ)) * ((u:Word K)*binaryInverse K u) := by ring
      _ = z := by rw [hi,mul_one,←Nat.cast_ofNat (R:=Word K) (n:=2),←Nat.cast_pow,←Nat.cast_mul,de,ZMod.natCast_zmod_val]
  · have zero : z.val=0 := by
      have dz' : 2^K ∣ z.val := by simpa [e, Nat.min_eq_right (by omega : K≤f.twos)] using dz
      exact Nat.eq_zero_of_dvd_of_lt dz' (ZMod.val_lt _)
    have zz : z=0 := (ZMod.val_eq_zero ..).mp zero
    simp [coefficient, zz]

end Paper7.DenseNewton

#print axioms Paper7.DenseNewton.binaryInverse_correct
#print axioms Paper7.DenseNewton.binaryInverse_gates
#print axioms Paper7.DenseNewton.coefficient_correct
