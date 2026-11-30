import Paper7.WordSimulationPrimitives
import Paper7.WordSimulationMachine
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! A log-round shared bit circuit for unit inversion. Each round is two
multiplications and a subtraction on actual width-w bit vectors. -/

namespace Paper7.WordSimulation

/-- Hardwired bit pattern. Both literals are shared across every port. -/
def literal {I : Type} (v : BitVec w) : Block I (Fin w) :=
  (Block.fork (.constant false) (.constant true)).project (fun j =>
    if v.getLsbD j then .inr () else .inl ())

@[simp] theorem literal_run {I : Type} (v : BitVec w) (a : I → Bool) :
    (literal v).run a = bits v := by
  funext j
  change (Sum.elim (fun _ : Unit => false) (fun _ : Unit => true)
    (if v.getLsbD j then .inr () else .inl ())) = v.getLsbD j
  cases v.getLsbD j <;> rfl

@[simp] theorem literal_gates {I : Type} (v : BitVec w) : (literal (I := I) v).gates = 2 := rfl

/-- General shared binary composition. -/
def RingOp.join {I : Type} (op : RingOp) (l r : Block I (Fin w)) : Block I (Fin w) :=
  .seq (.fork l r) (op.block Sum.inl Sum.inr)

theorem RingOp.join_correct {I : Type} (op : RingOp) (l r : Block I (Fin w)) (a : I → Bool) :
    (op.join l r).run a = bits (op.eval (bitWord (l.run a)) (bitWord (r.run a))) := by
  exact RingOp.block_correct _ _ _ _

theorem RingOp.join_cost {I : Type} (op : RingOp) (l r : Block I (Fin w)) :
    (op.join l r).gates ≤ l.gates+r.gates+(w+w+1)+op.extra w := by
  dsimp only [RingOp.join, Block.gates]
  have h := op.block_cost (Sum.inl : Fin w → Fin w ⊕ Fin w) Sum.inr
  omega

def newtonValue {R : Type*} [CommRing R] (u : R) : ℕ → R
  | 0 => 1
  | t+1 => let y := newtonValue u t; y*(2-u*y)

theorem newton_residual {R : Type*} [CommRing R] (u : R) (t : ℕ) :
    1-u*newtonValue u t = (1-u)^(2^t) := by
  induction t with
  | zero => simp [newtonValue]
  | succ t ih =>
    have h := congrArg (fun r : R => r^2) ih
    rw [pow_succ, pow_mul]
    calc
      _ = (1-u*newtonValue u t)^2 := by simp only [newtonValue]; ring
      _ = _ := h

theorem word_two_pow_zero (w : ℕ) : (2 : BitVec w)^w = 0 := by
  have h : ((2^w : ℕ) : BitVec w) = 0 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat w (2^w)).toNat = 0
    rw [BitVec.toNat_ofNat, Nat.mod_self]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem odd_residual_divisible (u : BitVec w) (hu : u.toNat % 2 = 1) :
    (2 : BitVec w) ∣ 1-u := by
  have hn : u.toNat = 1+2*(u.toNat/2) := by omega
  have h : u = 1+2*((u.toNat/2 : ℕ) : BitVec w) := by
    calc
      _ = (u.toNat : BitVec w) := by simp [BitVec.natCast_eq_ofNat]
      _ = ((1+2*(u.toNat/2) : ℕ) : BitVec w) := congrArg (fun n : ℕ => (n : BitVec w)) hn
      _ = _ := by push_cast; rfl
  refine ⟨-((u.toNat/2 : ℕ) : BitVec w), ?_⟩
  nth_rw 1 [h]
  ring

theorem odd_newton_inverse (u : BitVec w) (hu : u.toNat % 2 = 1) :
    u*newtonValue u (Nat.clog 2 w) = 1 := by
  obtain ⟨t, ht⟩ := odd_residual_divisible u hu
  have h := newton_residual u (Nat.clog 2 w)
  have hpow : (2 : BitVec w)^(2^(Nat.clog 2 w)) = 0 :=
    pow_eq_zero_of_le (Nat.le_pow_clog (by decide : 1 < 2) w) (word_two_pow_zero w)
  rw [ht, mul_pow, hpow, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- One full Newton update retaining the original accumulator as a wire. -/
def updateInverse (w : ℕ) : Block (Fin w ⊕ Fin w) (Fin w) :=
  let prod := RingOp.mul.block Sum.inl Sum.inr
  let correction := RingOp.sub.join (literal (2 : BitVec w)) (.wire Sum.inr)
  let finish := RingOp.mul.block (fun i => .inl (.inl (.inr i))) Sum.inr
  prod.thread (correction.thread finish)

theorem updateInverse_correct (u y : Word w) :
    (updateInverse w).run (Sum.elim u y) = bits (bitWord y * (2-bitWord u*bitWord y)) := by
  simp only [updateInverse, Block.run_thread, RingOp.block_correct, RingOp.join_correct,
    RingOp.eval, literal_run, bitWord_bits, Block.run]
  change bits (bitWord y * bitWord (bits (2-bitWord (bits (bitWord u*bitWord y))))) = _
  rw [bitWord_bits, bitWord_bits]

theorem updateInverse_cost (w : ℕ) : (updateInverse w).gates ≤ 80*(w+1)^2 := by
  simp only [updateInverse, Block.gates_thread]
  have h1 := RingOp.block_cost .mul (Sum.inl : Fin w → Fin w ⊕ Fin w) Sum.inr
  have h2 := RingOp.join_cost .sub (literal (I := (Fin w ⊕ Fin w) ⊕ Fin w) (2 : BitVec w))
    (Block.wire Sum.inr)
  have h3 := RingOp.block_cost .mul
    (fun i : Fin w => (Sum.inl (Sum.inl (Sum.inr i)) : ((Fin w ⊕ Fin w) ⊕ Fin w) ⊕ Fin w)) Sum.inr
  simp only [RingOp.extra, literal_gates, Block.gates] at h1 h2 h3
  nlinarith

def inverseCircuit (w : ℕ) : ℕ → Block (Fin w) (Fin w)
  | 0 => literal (1 : BitVec w)
  | t+1 => .seq (.fork (.wire id) (inverseCircuit w t)) (updateInverse w)

theorem inverseCircuit_correct (u : Word w) (t : ℕ) :
    (inverseCircuit w t).run u = bits (newtonValue (bitWord u) t) := by
  induction t with
  | zero => exact literal_run _ _
  | succ t ih =>
    change (updateInverse w).run (Sum.elim u ((inverseCircuit w t).run u)) = _
    rw [ih, updateInverse_correct, bitWord_bits]
    rfl

theorem inverseCircuit_cost (w t : ℕ) : (inverseCircuit w t).gates ≤ 2+t*(80*(w+1)^2) := by
  induction t with
  | zero => simp [inverseCircuit]
  | succ t ih =>
    simp only [inverseCircuit, Block.gates, Nat.zero_add, Nat.add_mul, Nat.one_mul]
    have h := updateInverse_cost w
    omega

/-- The returned bits are an actual multiplicative inverse in the current
finite word. Off-promise arithmetic still defines a total bit circuit. -/
theorem unit_inverse_simulation (w : ℕ) :
    ∃ c : Block (Fin w) (Fin w), c.gates ≤ 2+Nat.clog 2 w*(80*(w+1)^2) ∧
      ∀ u : Word w, (bitWord u).toNat % 2 = 1 → bitWord u * bitWord (c.run u) = 1 := by
  refine ⟨inverseCircuit w (Nat.clog 2 w), inverseCircuit_cost .., ?_⟩
  intro u hu
  rw [inverseCircuit_correct, bitWord_bits]
  exact odd_newton_inverse _ hu

end Paper7.WordSimulation

#print axioms Paper7.WordSimulation.newton_residual
#print axioms Paper7.WordSimulation.odd_newton_inverse
#print axioms Paper7.WordSimulation.updateInverse_correct
#print axioms Paper7.WordSimulation.updateInverse_cost
#print axioms Paper7.WordSimulation.inverseCircuit_correct
#print axioms Paper7.WordSimulation.inverseCircuit_cost
#print axioms Paper7.WordSimulation.unit_inverse_simulation
