import WireRate
import OfficialDensity

set_option autoImplicit false
namespace SharpETH.Compact

/-- Turn the per-bucket binomial widths into an explicit native wire
budget at s = nν. No cost or layout property is assumed beyond the stated
row incidence and mode caps; the theorem applies to each legal vector. -/
theorem wire_budget_at_density {α : Type} (s : Finset α)
    (inc deg : α → Nat) {n K A C c : Nat} (hn : 4 ≤ n)
    (hs : s.card ≤ A*n) (hK : K ≤ C*n)
    (hlegal : ∀ a ∈ s, deg a ≤ inc a)
    (hmode : (∑ a ∈ s, deg a) ≤ K)
    (hinc : (∑ a ∈ s, inc a) ≤ K*(Nat.clog 2 n)^c) :
    (∑ a ∈ s, Nat.clog 2 ((inc a).choose (deg a))) ≤
      (A+C*(c+3))*(n*officialDensity n) := by
  have hν : 1 ≤ officialDensity n := officialDensity_eventually 1 n (by norm_num; omega)
  have h₁ : A*n ≤ A*(n*officialDensity n) :=
    Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left n hν)
  have h₂ : c*officialDensity n+3 ≤ (c+3)*officialDensity n := by
    rw [Nat.add_mul]
    apply Nat.add_le_add_left
    simpa using Nat.mul_le_mul_left 3 hν
  calc
    _ ≤ s.card + K*(c*officialDensity n+3) :=
      wire_budget_polylog s inc deg K (Nat.clog 2 n) c hlegal hmode hinc
    _ ≤ A*(n*officialDensity n) + (C*n)*((c+3)*officialDensity n) :=
      Nat.add_le_add (hs.trans h₁) (Nat.mul_le_mul hK h₂)
    _ = _ := by ring

#print axioms wire_budget_at_density
end SharpETH.Compact

