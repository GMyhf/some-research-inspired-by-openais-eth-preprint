import NativePeakWriter

/-! An explicit physical materializer used only as an executable
substitute: it copies already-available binary source digits to a fresh
output track on the same tape in one forward run. It does not compute
the numerator from an arbitrary permission program. -/
namespace CP131.PeakWriter.BitCopy
open Paper7.WordSimulation.MultiTape
set_option maxHeartbeats 1200000

def action (v : Query 0 1 2 → Bool) : Action 0 1 2 :=
  ⟨Fin.elim0, fun _ _ => v (.inr (0,0)), fun _ => 2⟩

def machine : Machine 0 1 2 :=
  ⟨Vector.ofFn fun i => some (action (decodeKey i))⟩

def start (n : Nat) : Config 0 1 2 :=
  ⟨Fin.elim0, fun _ => 0, fun _ z j => if j = 0 then n.testBit z.toNat else false⟩

theorem action_at (C : Config 0 1 2) :
    result machine (code (read C)) = action (read C) := by
  change (Vector.ofFn (fun i => some (action (decodeKey i))))[(code (Paper7.WordSimulation.MultiTape.read C)).val].getD _ = _
  rw [Vector.getElem_ofFn, decode_code]
  rfl

theorem step_at (C : Config 0 1 2) :
    step machine C = ⟨Fin.elim0, fun j => C.head j+1,
      fun j z h => if z=C.head j then C.tape 0 (C.head 0) 0 else C.tape j z h⟩ := by
  unfold step
  rw [action_at]
  rfl

theorem sweep (n t : Nat) :
    let C := run machine (start n) t
    C.head 0 = (t : Int) ∧
    (∀ z : Int, C.tape 0 z 0 = n.testBit z.toNat) ∧
    (∀ j : Nat, j < t → C.tape 0 (j : Int) 1 = n.testBit j) := by
  induction t with
  | zero => simp [run, start]
  | succ t ih =>
    obtain ⟨head, source, written⟩ := ih
    simp only [run, step_at]
    refine ⟨?_, ?_, ?_⟩
    · rw [head]
      omega
    · intro z
      by_cases eq : z = (run machine (start n) t).head 0
      · rw [if_pos eq, ← eq, source]
      · rw [if_neg eq, source]
    · intro j hj
      rw [head]
      by_cases eq : j = t
      · subst j
        simp [source]
      · have neq : (j : Int) ≠ (t : Int) := by omega
        rw [if_neg neq, written j (by omega)]

theorem materializer_bound (a numerator quotient width T : Nat)
    (equation : numerator = 2^a * quotient) (nonzero : quotient ≠ 0)
    (fits : numerator < 2^width) (peak : 2^T ≤ a+1) :
    (∀ j : Nat, j < width → (run machine (start numerator) width).tape 0 (j : Int) 1 =
      numerator.testBit j) ∧ 2^T ≤ width := by
  have copied := (sweep numerator width).2.2
  refine ⟨copied, ?_⟩
  apply native_clock_of_blank_binary_write machine (start numerator) 0 1 0
    a numerator quotient width width T peak equation nonzero fits
  · simp [start]
  · intro j hj
    simp [start]
  · simpa using copied

/-- If this explicit writer is made to copy the literal divisor itself,
the same copy run charges the bound even when the quotient is zero.
The divisor's source bits are supplied, not generated in this theorem. -/
theorem dense_divisor_materializer (a T : Nat) (peak : 2^T ≤ a+1) :
    (run machine (start (2^a)) (a+1)).tape 0 (a : Int) 1 = true ∧
      2^T ≤ a+1 := by
  refine ⟨?_, peak⟩
  exact ((sweep (2^a) (a+1)).2.2 a (by omega)).trans Nat.testBit_two_pow_self

#print axioms sweep
#print axioms materializer_bound
#print axioms dense_divisor_materializer
end CP131.PeakWriter.BitCopy
