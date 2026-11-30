import Paper7.AlgebraSwitchDigit
import Paper7.AlgebraSourcePrice

/-! The two low-order statistics use one actual sign on each marked arc of
the four-vertex Hamiltonian switch. Every scalar product reads only its
owner's physical positive unit signs, including when the owners coincide. -/

namespace Paper7.SwitchDigitCNF

open Finset HCSwitch CopyCuts SwitchDigit
open scoped BigOperators Classical

variable {N k K : ℕ} (large : 2 ≤ N) (fit : 4 * k ≤ N) (σ : Equiv.Perm (Fin N))
  (pick : Fin k → Bool → Fin 3) (rep : Edge N → Fin K)

private theorem on_path (i : Fin k) (b : Bool) :
    edge (ring fit σ) (directed (ring fit σ) i (b, pick i b)).1 (directed (ring fit σ) i (b, pick i b)).2 := by
  let S := ring fit σ
  let a := directed S i (b, pick i b)
  let choice := fun _ : Fin k => b
  have follows : route S choice a.1 = a.2 := (uses S choice i b (pick i b)).mpr rfl
  exact follows ▸ (supports S (route S choice)).mpr (route_shape S choice) a.1

noncomputable def marked (i : Fin k) (b : Bool) : Edge N :=
  ⟨directed (ring fit σ) i (b, pick i b), edge_loopless _ (avoids_self large σ) (on_path fit σ pick i b)⟩

noncomputable def pin (i : Fin k) (b : Bool) : Port N K :=
  let e := marked large fit σ pick i b
  (e, rep e)

theorem injective : Function.Injective (fun t : Fin k × Bool => pin large fit σ pick rep t.1 t.2) := by
  intro t u eq
  have edgeEq := congrArg (fun p : Port N K => p.1.val) eq
  have h := distinct (ring fit σ) edgeEq
  exact Prod.ext h.1 (congrArg Prod.fst h.2)

noncomputable def setting (s : Fin k → Bool → Bool) (p : Port N K) : Bool :=
  if p.2 = rep p.1 then decide (enabled (ring fit σ) pick s p.1.val.1 p.1.val.2) else true

theorem exposes (s : Fin k → Bool → Bool) (i : Fin k) (b : Bool) :
    setting fit σ pick rep s (pin large fit σ pick rep i b) = s i b := by
  let S := ring fit σ
  let a := directed S i (b, pick i b)
  have allowed : enabled S pick s a.1 a.2 ↔ s i b = true := by
    constructor
    · intro h; exact h.2 i b rfl
    · intro h; refine ⟨on_path fit σ pick i b, ?_⟩
      intro j c eq
      have distinct := HCSwitch.distinct S eq
      have first : i = j := distinct.1
      have second : b = c := congrArg Prod.fst distinct.2
      simpa only [← first, ← second] using h
  change (if rep (marked large fit σ pick i b) = rep (marked large fit σ pick i b) then
    decide (enabled S pick s a.1 a.2) else true) = s i b
  rw [if_pos rfl]
  exact (decide_eq_decide.mpr allowed).trans Bool.decide_eq_true

include large in
theorem physical_paths (root : Fin N) (s : Fin k → Bool → Bool) :
    countCNF root (setting fit σ pick rep s) = paths s :=
  HCSwitch.fixed_restriction rep root large fit σ pick s

variable {A : Type} [Fintype A] [DecidableEq A] (owner : Port N K → A)

noncomputable def measured (target : Bool) (x : Port N K → Bool) : ℕ :=
  ∑ i : Fin k, ∏ a : A, ownedPair owner (pin large fit σ pick rep i false)
    (pin large fit σ pick rep i true) target a (fun p => x p.val)

theorem measurement (s : Fin k → Bool → Bool) (target : Bool) :
    measured large fit σ pick rep owner target (setting fit σ pick rep s) = stat s target := by
  unfold measured stat
  apply sum_congr rfl
  intro i _
  rw [owned_product, exposes, exposes]

noncomputable def packet (x : Port N K → Bool) : Fin (2 ^ (bits k + 1)) :=
  ⟨2 ^ bits k - measured large fit σ pick rep owner false x,
    by rw [pow_succ]; have := Nat.two_pow_pos (bits k); omega⟩

theorem packet_eq (s : Fin k → Bool → Bool) :
    packet large fit σ pick rep owner (setting fit σ pick rep s) = word s := by
  apply Fin.ext
  change 2 ^ bits k - measured _ _ _ _ _ _ _ _ = _
  rw [measurement]; rfl

theorem original (root : Fin N) (s : Fin k → Bool → Bool) :
    let x := setting fit σ pick rep s
    let w := packet large fit σ pick rep owner x
    let m := measured large fit σ pick rep owner true x
    let bit := w.val.testBit (bits k)
    Fintype.card (Bool × Fin k) = 2 * k ∧
    bit = decide (0 < countCNF root x) ∧
    (w.val - w.val % 2 ^ bits k) / 2 ^ bits k = bit.toNat ∧
    doubles m bit.toNat = countCNF root x ∧
    countCNF root x < 2 ^ (k + 1) ∧ m ≤ k ∧
    (countCNF root x ≤ 1 → bit.toNat = countCNF root x) := by
  dsimp only
  rw [packet_eq, measurement, physical_paths large fit σ pick rep]
  have c := whole s
  exact ⟨by simp, decide_paths s, exact_quotient s, c.1, c.2.1, c.2.2, promise s⟩

theorem middle_slice (root : Fin N) (δ : Fin k → Bool) (x y : DecisionMinor.Slice (Fin k) (k / 2)) :
    let s := SwitchRank.signs δ (DecisionMinor.bits x) (DecisionMinor.bits y)
    let input := setting fit σ pick rep s
    ((packet large fit σ pick rep owner input).val.testBit (bits k)).toNat = countCNF root input := by
  dsimp only
  rw [packet_eq, physical_paths large fit σ pick rep]
  apply promise
  change DecisionMinor.number δ (DecisionMinor.bits x) (DecisionMinor.bits y) ≤ 1
  rw [DecisionMinor.identity]
  split <;> omega

#print axioms injective
#print axioms exposes
#print axioms physical_paths
#print axioms measurement
#print axioms original
#print axioms middle_slice

end Paper7.SwitchDigitCNF
