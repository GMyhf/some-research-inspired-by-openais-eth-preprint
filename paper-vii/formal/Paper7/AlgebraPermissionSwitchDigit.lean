import Paper7.AlgebraPermissionDegree
import Paper7.AlgebraSwitchDigit

/-! The matching logarithmic digit upper bound uses the very six-switch
CNF restriction used in the polynomial and digit lower bounds. -/

namespace Paper7.PermissionSwitchDigit

open Finset WordRestriction SwitchDigit
open scoped Classical BigOperators

variable {N k K u : ℕ} {A G : Type} [Fintype G] [DecidableEq G] (s : Source N k K u A)
  (owner : CopyCuts.Port N K → G)

noncomputable def measured (target : Bool) (z : CopyCuts.Port N K → Bool) : ℕ :=
  ∑ i : Fin k, ∏ g : G, ownedPair owner (pin s (i,false)) (pin s (i,true))
    target g (fun p => z p.val)

theorem gauge (b : Fin k → Bool → Bool) (target : Bool) :
    measured s owner target (assignment s b) = stat b target := by
  unfold measured stat
  apply sum_congr rfl
  intro i _
  rw [owned_product, live_value, live_value]

noncomputable def packet (z : CopyCuts.Port N K → Bool) : Fin (2 ^ (bits k + 1)) :=
  ⟨2 ^ bits k - measured s owner false z, by rw [pow_succ]; have := Nat.two_pow_pos (bits k); omega⟩

theorem original (root : Fin N) (large : 2 ≤ N) (b : Fin k → Bool → Bool) :
    let z := assignment s b
    let w := packet s owner z
    let bit := w.val.testBit (bits k)
    let doublesNeeded := measured s owner true z
    bit = decide (0 < CopyCuts.countCNF root z) ∧
    (w.val - w.val % 2 ^ bits k) / 2 ^ bits k = bit.toNat ∧
    doubles doublesNeeded bit.toNat = CopyCuts.countCNF root z ∧
    CopyCuts.countCNF root z < 2 ^ (k+1) ∧ doublesNeeded ≤ k ∧
    (CopyCuts.countCNF root z ≤ 1 → bit.toNat = CopyCuts.countCNF root z) := by
  dsimp only
  have q : packet s owner (assignment s b) = SwitchDigit.word b := by
    apply Fin.ext
    change 2 ^ bits k - measured s owner false (assignment s b) = _
    rw [gauge]
    rfl
  rw [q, gauge, WordRestriction.count s root large]
  exact ⟨decide_paths b,exact_quotient b,(whole b).1,(whole b).2.1,(whole b).2.2,promise b⟩

#print axioms gauge
#print axioms original

end Paper7.PermissionSwitchDigit
