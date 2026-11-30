import Paper7.NativeDfsTimeEnvelope
/-! The two exponent factors at the root originate in the measured
number of dispatcher exchanges and the actual cost of a stopped local
query. The polynomial import/export cost is added only once. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rate

theorem stack_total {P logic shell n x u t T K J s δ:ℕ}
    (count:(n:ℝ)≤gain K s δ) (local_:(x:ℝ)≤(P:ℝ)*(T+1:ℕ)*gain J s δ)
    (run_:u≤(n+1)*(logic+28*x)) (outer:t≤shell+u):
    (t:ℝ)≤((shell+2*(logic+28*P):ℕ):ℝ)*(T+1:ℕ)*gain (K+J) s δ:=by
  let a:=gain K s δ;let b:=gain J s δ;let m:ℝ:=(T+1:ℕ)
  have aa:1≤a:=gain_one ..;have bb:1≤b:=gain_one ..;have mm:1≤m:=by change (1:ℝ)≤(T+1:ℕ);exact_mod_cast Nat.le_add_left 1 T
  have tt:1≤m*b:=one_le_mul_of_one_le_of_one_le mm bb
  have tx:(x:ℝ)≤P*(m*b):=by rw [←mul_assoc];exact local_
  have n_:(n:ℝ)+1≤2*a:=by change (n:ℝ)≤a at count;linarith only [count,aa]
  have body:(logic:ℝ)+28*x≤(logic+28*P)*(m*b):=by
    have j:=(le_mul_of_one_le_right (Nat.cast_nonneg logic) tt)
    rw [add_mul];exact add_le_add j (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left tx (by norm_num:0≤(28:ℝ)))
  have inner:(u:ℝ)≤(n+1:ℝ)*(logic+28*x):=by exact_mod_cast run_
  have pre:(t:ℝ)≤shell+u:=by exact_mod_cast outer
  have w:=inner.trans (mul_le_mul n_ body (by positivity) (by positivity))
  have c:1≤m*(a*b):=one_le_mul_of_one_le_of_one_le mm (one_le_mul_of_one_le_of_one_le aa bb)
  calc (t:ℝ)≤shell+u:=pre
       _≤shell*(m*(a*b))+(2*a)*((logic+28*P)*(m*b)):=add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) c) w
       _=((shell+2*(logic+28*P):ℕ):ℝ)*(T+1:ℕ)*(a*b):=by push_cast;dsimp only [m];push_cast;ring
       _=_:=by rw [show a*b=gain (K+J) s δ from gain_add ..]

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.stack_total
