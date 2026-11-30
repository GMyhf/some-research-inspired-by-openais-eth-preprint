import Paper7.NativeDfsLocalFee
/-! Conversion between actual integer clocks and the real exponent
of the printed recurrence, including the small-scale log-ratio case. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rate

def gain (K s δ:ℕ):ℝ:=(2:ℝ)^((K:ℝ)*CircuitBlocks.fee s δ)
def localTime (P T K s δ:ℕ):ℕ:=⌊(P:ℝ)*(T+1:ℕ)*gain K s δ⌋₊

theorem gain_one (K s δ:ℕ):1≤gain K s δ:=
  Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (CircuitBlocks.fee_nonneg ..))

theorem gain_add (J K s δ:ℕ):gain J s δ*gain K s δ=gain (J+K) s δ:=by
  unfold gain;rw [Nat.cast_add,add_mul,Real.rpow_add (by norm_num:0<(2:ℝ))]

theorem local_le (P T K s δ:ℕ):(localTime P T K s δ:ℝ)≤(P:ℝ)*(T+1:ℕ)*gain K s δ:=by
  apply Nat.floor_le;exact mul_nonneg (by positivity) (zero_le_one.trans (gain_one K s δ))

theorem add_clock {node rest P t u T K s δ:ℕ} (base:node+rest≤P)
    (ran:u≤node+t) (paid:(t:ℝ)≤(rest:ℝ)*(T+1:ℕ)*gain K s δ):u≤localTime P T K s δ:=by
  let a:=(T+1:ℕ)*gain K s δ
  have one:1≤a:=one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos T) (gain_one ..)
  have step:(node:ℝ)≤node*a:=le_mul_of_one_le_right (Nat.cast_nonneg _) one
  apply Nat.le_floor
  rw [mul_assoc] at paid ⊢
  have bound:(node:ℝ)+rest≤P:=by exact_mod_cast base
  calc (u:ℝ)≤node+t:=by exact_mod_cast ran
       _≤node*a+rest*a:=add_le_add step paid
       _=(node+rest)*a:=by ring
       _≤_:=mul_le_mul_of_nonneg_right bound (zero_le_one.trans one)

theorem root_clock (K s δ:ℕ) (dp:0<δ) (sp:0<s):
    (clock K s (s/δ).log2 0:ℝ)≤gain (2*K) s δ:=by
  let l:=(s/δ).log2
  have cap:share s l 0≤2*CircuitBlocks.fee s δ:=by
    by_cases h:0<l
    · exact root_fee sp dp h
    · have zero:l=0:=by omega
      rw [zero,share];simp only [Nat.cast_zero,Real.sqrt_zero,zero_mul,div_zero]
      exact mul_nonneg (by norm_num) (CircuitBlocks.fee_nonneg ..)
  have floor_:(clock K s l 0:ℝ)≤(2:ℝ)^((K:ℝ)*share s l 0):=Nat.floor_le (by positivity)
  apply floor_.trans;apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left cap (show (0:ℝ)≤K by positivity)]

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.root_clock
