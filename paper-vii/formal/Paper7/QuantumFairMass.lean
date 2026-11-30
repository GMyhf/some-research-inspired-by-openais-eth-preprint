import Paper7.QuantumFairWords

/-! The two finite-horizon output probabilities count the actual fair
strings; the leftover mass is exactly the probability of needing more
bits. The two limits are complementary even at dyadic thresholds. -/
namespace Paper7.QuantumDyadic
open QuantumSurd Filter Topology
def hits (p a:Pair) (t:ℕ) (d:Decision):ℕ:=(((coins t).map (walk p a 0 0)).filter (fun q=>q==d)).length
noncomputable def share (p a:Pair) (t:ℕ) (d:Decision):ℝ:=(hits p a t d:ℝ)/2^t
theorem partition (p a:Pair) (t:ℕ):hits p a t .zero+hits p a t .one+hits p a t .more=2^t:=by
  have sum_ (xs:List Decision):(xs.filter (·==.zero)).length+(xs.filter (·==.one)).length+(xs.filter (·==.more)).length=xs.length:=by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>cases x <;>simp <;>omega
  simpa [hits,total] using sum_ ((coins t).map (walk p a 0 0))
theorem shares (p a:Pair) (t:ℕ):share p a t .zero+share p a t .one+share p a t .more=1:=by
  unfold share;rw [←add_div,←add_div,←Nat.cast_add,←Nat.cast_add,partition];push_cast;field_simp
theorem positive_share (p a:Pair) (t:ℕ) (d:Decision):0≤share p a t d:=by unfold share;positivity
theorem excess (p a:Pair) (pos:0<value p) (t:ℕ):share p a t .more≤(1/2:ℝ)^t:=by
  rw [share,one_div,inv_pow,←one_div];apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast undecided p a pos t
theorem zero_limit (p a:Pair) (pos:0<value p) (lo:0≤value a) (hi:value a≤value p):
    Tendsto (fun t=>share p a t .zero) atTop (𝓝 (value a/value p)):=by
  have eq:(fun t=>share p a t .zero)=ratio p a:=by funext t;rw [share,hits,accepted p a pos lo hi,ratio,counted p a pos lo hi]
  rw [eq];exact limit p a pos lo hi
theorem more_limit (p a:Pair) (pos:0<value p):Tendsto (fun t=>share p a t .more) atTop (𝓝 0):=
  squeeze_zero (fun t=>positive_share p a t .more) (excess p a pos)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
theorem one_limit (p a:Pair) (pos:0<value p) (lo:0≤value a) (hi:value a≤value p):
    Tendsto (fun t=>share p a t .one) atTop (𝓝 (1-value a/value p)):=by
  have eq:(fun t=>share p a t .one)=fun t=>1-share p a t .zero-share p a t .more:=by
    funext t;linarith [shares p a t]
  rw [eq];simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (zero_limit p a pos lo hi)).sub (more_limit p a pos)
theorem explicit_zero (p a:Pair) (pos:0<value p) (val:value a=0) (t:ℕ):share p a t .zero=0:=by
  rw [share,hits,accepted p a pos val.ge (val.trans_le pos.le) t,val];simp
theorem explicit_one (p a:Pair) (pos:0<value p) (val:value a=value p) (t:ℕ):share p a t .one=0:=by
  have Z:share p a t .zero=1:=by
    rw [share,hits,accepted p a pos (val ▸ pos.le) val.le t,val,div_self pos.ne',mul_one]
    have cp:(2:ℝ)^t=((2^t:ℕ):ℝ):=by norm_num
    rw [cp,Nat.floor_natCast,div_self (by positivity)]
  have A:=positive_share p a t .one;have B:=positive_share p a t .more
  linarith [shares p a t]
#print axioms one_limit
#print axioms excess
end Paper7.QuantumDyadic
