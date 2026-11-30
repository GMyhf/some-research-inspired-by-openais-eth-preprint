import Paper7.OrdinaryMenuMarkerGrowth
import Paper7.AlgebraMenuSchedule

/-! The printed alphabet and packet length meet the full collision and
deletion estimates, for any fixed constant in the quadratic padding. -/
noncomputable section
namespace Paper7.OrdinaryMenuCells.Schedule
open Filter SourceSeats
open scoped Topology

abbrev dimension (m : ℕ) := SourceSchedule.bits (Nat.clog 2 m)
abbrev cells (m : ℕ) := Fintype.card (Cell (dimension m) 64)
abbrev degree (m : ℕ) := ⌈(m:ℝ)^(9/10:ℝ)⌉₊

theorem cells_pow (m : ℕ) : cells m=2^(12*dimension m) := by
  simp only [cells,Cell,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_add]
  change (2^6:ℕ)^(dimension m+dimension m)=_
  rw [←pow_mul]
  congr 1
  omega

set_option exponentiation.threshold 2000 in
theorem scales {m : ℕ} (large : 1<m) :
    ((2^dimension m:ℕ):ℝ)≤(m:ℝ)^(1/1000:ℝ) ∧ (cells m:ℝ)≤(m:ℝ)^(1/1000:ℝ) := by
  have lower := Nat.pow_pred_clog_lt_self (b:=2) (by decide) large
  have pos := Nat.clog_pos (b:=2) (by decide) large
  have exponent : (12*dimension m)*1000≤Nat.clog 2 m-1 := by
    unfold dimension SourceSchedule.bits
    omega
  have d : (cells m)^1000≤m := by
    rw [cells_pow,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) exponent).trans lower.le
  have dreal : (cells m:ℝ)≤(m:ℝ)^(1/1000:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    change (cells m:ℝ)^((1000:ℕ):ℝ)≤_
    rw [Real.rpow_natCast]
    exact_mod_cast d
  refine ⟨le_trans ?_ dreal,dreal⟩
  exact_mod_cast (show 2^dimension m≤cells m by
    rw [cells_pow];exact Nat.pow_le_pow_right (by decide) (by omega))

def Ample (C m : ℕ) : Prop :=
  32*degree m*(cells m)^2≤m ∧ 1024*(2*2^dimension m*64)*64^2≤m ∧
  ∀h:ℕ,h*h≤C*m→4*(64*64)*(2^dimension m)*h≤m

theorem eventually_ample (C : ℕ) : ∀ᶠ m:ℕ in atTop,Ample C m := by
  filter_upwards [margins 64,absorb (4*64^2*((C:ℝ)+1)) (1/1000+1/2) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with m enough cost large
  obtain ⟨L,D⟩ := scales (show 1<m by omega)
  have room := enough (2^dimension m) (cells m) 0 L D (by simp)
  refine ⟨room.1,room.2.1,?_⟩
  intro h hh
  have hh' : (h:ℝ)*h≤(C:ℝ)*m := by exact_mod_cast hh
  have hroot := Real.sqrt_le_sqrt hh'
  rw [Real.sqrt_mul_self (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (m:ℝ)] at hroot
  have c : Real.sqrt (C:ℝ)≤(C:ℝ)+1 := by
    nlinarith only [Real.sq_sqrt (show 0≤(C:ℝ) by positivity),sq_nonneg (Real.sqrt (C:ℝ)-1)]
  have bound : (h:ℝ)≤((C:ℝ)+1)*(m:ℝ)^(1/2:ℝ) :=
    hroot.trans (mul_le_mul_of_nonneg_right c (by positivity))
  have product := mul_le_mul L bound (by positivity) (by positivity)
  have result : 4*(64*64)*((2^dimension m:ℕ):ℝ)*h≤(m:ℝ) := by
    calc
      _ = (4*64^2)*(((2^dimension m:ℕ):ℝ)*h) := by ring
      _ ≤ (4*64^2)*((m:ℝ)^(1/1000:ℝ)*(((C:ℝ)+1)*(m:ℝ)^(1/2:ℝ))) :=
        mul_le_mul_of_nonneg_left product (by positivity)
      _ = (4*64^2*((C:ℝ)+1))*(m:ℝ)^(1/1000+1/2:ℝ) := by
        rw [Real.rpow_add (by exact_mod_cast (show 0<m by omega))]; ring
      _ ≤ _ := cost
  exact_mod_cast result

def cutoff (C : ℕ) : ℕ := Classical.choose (eventually_atTop.mp (eventually_ample C))
theorem at_size {C m : ℕ} (large : cutoff C≤m) : Ample C m :=
  Classical.choose_spec (eventually_atTop.mp (eventually_ample C)) m large

end Paper7.OrdinaryMenuCells.Schedule
#print axioms Paper7.OrdinaryMenuCells.Schedule.scales
#print axioms Paper7.OrdinaryMenuCells.Schedule.at_size
