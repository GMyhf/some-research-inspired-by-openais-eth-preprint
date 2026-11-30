import Paper7.OrdinaryMenuPaddedCuts
import Paper7.AlgebraPermissionMixedPrinted
/-! Infer the six-switch width and receiver prices for the two actual
owner maps on the fixed positive permission cube. Increasing the MAIN
incidence count changes the absolute multiplier and preserves the
original inverse-square-root dependence. -/
namespace Paper7.OrdinaryMenuCore
open Finset SourceUnions HeavyWords RouteBias TwoLayouts TwoSchedule CopyCuts PhysicalCells ReceiverHosts
open scoped Classical BigOperators
variable {N K u v CM CD:ℕ} {A B:Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Nonempty (Fin K)]
local notation "cap_" => max CM CD
local notation "Q" => Fintype.card (Coordinates u v)
abbrev margins (N C:ℕ) {u v:ℕ} (q:Coordinates u v):=margin (N/6) (C*width q)

theorem cuts_price (root:Fin N) (x:Port N K→Word u A) (y:Port N K→Word v B)
    (left:∀w,Fintype.card A^(u+1)*size x w≤CM*Fintype.card (Port N K))
    (right:∀w,Fintype.card B^(v+1)*size y w≤CD*Fintype.card (Port N K))
    (a:10*CM≤9*Fintype.card A) (b:10*CD≤9*Fintype.card B)
    (pos:0<cap_) (large:12≤N) (funds:threshold (cap_*Q)≤N/6):
    ∃z:Choice (TwoPrinted.fit N) x y (margins N cap_),Prices z root ∧
      ∀q:Coordinates u v,N≤30720000*margins N cap_ q*(cap_*width q).sqrt:=by
  have bounds(q:Coordinates u v):=ready (Nat.mul_pos pos (route q).1) (Nat.mul_le_mul_left cap_ (route q).2) funds
  have up:Q≤cap_*Q:=Nat.le_mul_of_pos_left _ pos
  obtain ⟨z⟩:=source_bias (by omega:8≤N) (TwoPrinted.fit N) x y left right a b (margins N cap_)
    (fun q=>(bounds q).1) (fun q=>by
      apply le_trans _ (bounds q).2.1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast up) (by decide:0≤(33:ℚ))) (Nat.cast_nonneg _))
    (fun q=>(bounds q).2.2.1)
  exact ⟨z,chosen z root (by omega) (fun _=>Nat.div_le_self ..),
    fun q=>original_scale large (Nat.mul_pos pos (route q).1) (Nat.mul_le_mul_left cap_ (route q).2) funds⟩

open Filter
open scoped Topology
theorem eventual_funds (C H:ℕ):∀ᶠ n:ℕ in atTop,∀q:ℕ,q≤H*Nat.clog 2 n→threshold (C*q)≤n/6:=by
  filter_upwards [MainSparse.clog_power_eventually (6*(528*640000^2)*(C*H)^2) 2] with n bound q cap
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  calc _=(6*(528*640000^2))*(C*q)^2:=by unfold threshold;ring
       _≤(6*(528*640000^2))*(C*(H*Nat.clog 2 n))^2:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left C cap) 2)
       _=(6*(528*640000^2)*(C*H)^2)*(Nat.clog 2 n)^2:=by ring
       _≤n:=bound
end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.cuts_price
#print axioms Paper7.OrdinaryMenuCore.eventual_funds
