import Paper7.AlgebraPermissionSharpPrefix

/-! A single failure event for the count retained and every coordinate in two
possibly different-width routes. The original first-four-position experiment
pays its own route width, giving `(1+q₀²+q₁²)/N`. -/
noncomputable section
namespace Paper7.PermissionSharpPrefix
open Finset Equiv DrawLaw TourSampling PairBias PermissionJointMoment PermissionPhysicalConcentration
  PermissionMenuSchedule PermissionExponentialTail PermissionMarkedDraw PermissionRetainedQuads MainAverage
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
variable {N k:ℕ} {J E Q:Type} [Fintype J] [Nonempty J] [Fintype E] [Fintype Q]
    (e:Live N J≃E)(β:E→ℚ)(v:Q→E×E→Bool→ℚ)

noncomputable def center (h:4*k≤N) (q:Q):ℝ:=law (probability e β) h (total e v q)

omit [Fintype E] [Fintype Q] in
theorem center_eq (h:6*k≤N) (q:Q):center e β v (show 4*k≤N by omega) q=average h (probability e β) (output e v q):=by
  unfold center;rw [joint _ h]
  apply mean_eq h (probability e β) (output e v q)
  exact normalized e β

omit [Fintype Q] in
theorem expectation (h:6*k≤N) (large:8≤N) (bb:∀x,|β x|≤1) (good:∀q u o,|v q u o|≤1) (q:Q):
    |center e β v (show 4*k≤N by omega) q-k*(mean (orient β v q):ℚ)|≤8*k/N:=by
  rw [center_eq e β v h];exact estimate e β v h bb good large q

private noncomputable def failed (h:4*k≤N) (r:Q→ℝ) (a:Fin k→(End4↪Fin N)) (m:Fin k→PairRounding.Option J):ℝ:=
  if ∃q,r q≤|total e v q a m-center e β v h q| then 1 else 0

omit [Fintype E] in
theorem failure_bound (h:6*k≤N) (large:8≤N) (bb:∀x,|β x|≤1) (good:∀q u o,|v q u o|≤1)
    (r:Q→ℝ) (rp:∀q,0<r q):
    law (probability e β) (show 4*k≤N by omega) (failed e β v (show 4*k≤N by omega) r) ≤∑q,68*(k:ℝ)/(r q)^2:=by
  let event (q:Q) (σ:Perm (Fin N)) (m:Fin k→PairRounding.Option J):=
    hit (r q) (statistic h (output e v q) σ m-average h (probability e β) (output e v q))
  rw [joint _ h]
  refine (PermissionExponentialTail.monotone h _ (nonnegative e β bb) (g:=fun σ m=>∑q,event q σ m) ?_).trans ?_
  · intro σ m
    dsimp only [failed]
    simp_rw [center_eq e β v h]
    split
    · rename_i bad
      obtain ⟨q,yes⟩:=bad
      have one:event q σ m=1:=if_pos yes
      rw [←one]
      apply single_le_sum _ (mem_univ q)
      intro j _;dsimp only [event,hit];split <;>norm_num
    · apply sum_nonneg;intro j _;dsimp only [event,hit];split <;>norm_num
  · rw [PermissionExponentialTail.sum h _ event]
    exact sum_le_sum (fun q _=>PermissionMenuChebyshev.tail e β v bb good h large q (r q) (rp q))

abbrev Cuts (a b:ℕ):=Option (Fin a⊕Fin b)
def width {a b:ℕ}:Cuts a b→ℕ
  | none=>1
  | some (.inl _)=>a
  | some (.inr _)=>b

theorem sum_widths (a b:ℕ):(∑i:Cuts a b,(width i:ℝ))=1+(a:ℝ)^2+(b:ℝ)^2:=by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [width,Nat.cast_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

omit [Fintype E] [Fintype Q] in
theorem two_routes {a b:ℕ} (h:6*k≤N) (large:8≤N)
    (v':Cuts a b→E×E→Bool→ℚ) (bb:∀x,|β x|≤1) (good:∀q u o,|v' q u o|≤1):
    let r:=fun q:Cuts a b=>radius N 2 (width q)
    law (probability e β) (show 4*k≤N by omega) (failed e β v' (show 4*k≤N by omega) r)≤
      1088000000000000000000*(1+(a:ℝ)^2+(b:ℝ)^2)/N:=by
  dsimp only
  have pos:0<N:=by omega
  have wp(i:Cuts a b):0<width i:=by
    rcases i with _|i
    · exact Nat.zero_lt_succ 0
    · rcases i with j|j <;>exact Nat.zero_lt_of_lt j.isLt
  have rp(i:Cuts a b):0<radius N 2 (width i):=div_pos (by exact_mod_cast pos) (by exact_mod_cast den_pos (by decide:0<2) (width i))
  refine (failure_bound e β v' h large bb good _ rp).trans ?_
  trans ∑i:Cuts a b,1088000000000000000000*(width i:ℝ)/N
  · apply sum_le_sum;intro i _
    exact (PermissionMenuCubic.per pos (by decide:0<2) (wp i) h).trans_eq (by norm_num)
  · rw [←sum_div,←mul_sum,sum_widths]

end Paper7.PermissionSharpPrefix
#print axioms Paper7.PermissionSharpPrefix.expectation
#print axioms Paper7.PermissionSharpPrefix.failure_bound
#print axioms Paper7.PermissionSharpPrefix.two_routes
