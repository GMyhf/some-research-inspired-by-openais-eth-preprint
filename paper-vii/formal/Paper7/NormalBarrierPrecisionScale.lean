import Paper7.NormalBarrierEdgeExpansion
import Paper7.CapacityPatternsAsymptotic

/-! Explicit dyadic estimates turn the precision formula into the
fixed, logarithmic and linear parameter regimes. Truncated edge
expansions are subexponential for every sublinear edge precision. -/

noncomputable section
namespace Paper7.NormalBarrier.IPPrecision
open scoped BigOperators Topology
open Filter CapacityPatternsFinite CapacityPatternsEntropy CapacityPatternsAsymptotic

theorem budget_le_volume (k p:ℕ) : budget k p+1≤volume k p := by
  let s := Finset.Icc 1 (min k p)
  have sub : insert 0 s⊆Finset.range (p+1) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|m
    · simp
    · have lo := (Finset.mem_Icc.mp m).2.trans (min_le_right ..)
      exact Finset.mem_range.mpr (by omega)
  have zero : 0∉s := by simp [s]
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => k.choose j) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert zero,Nat.choose_zero_right] at le
  simpa [Nat.add_comm,budget,volume,s] using le

theorem budget_all (k p:ℕ) : budget k p≤2^k := by
  have eq := (count_eq (Fin k) p).symm
  rw [Fintype.card_fin] at eq
  rw [eq,count,Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (by simp)

theorem budget_one (k:ℕ) : budget k 1=k := by cases k <;> simp [budget]

theorem block_choose (q j k:ℕ) (room:q*j≤k) : j^q≤k.choose q := by
  let D := Fin q × Fin j
  let U := (Finset.univ:Finset D).powersetCard q
  let code (x:Fin q→Fin j) := Finset.univ.image (fun i => (i,x i))
  have count (x:Fin q→Fin j) : (code x).card=q := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]; simp
  let f (x:Fin q→Fin j) : ↥U := ⟨code x,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,count x⟩⟩
  have inj : Function.Injective f := by
    intro x y eq; funext i
    have same : code x=code y := congrArg Subtype.val eq
    have mem : (i,x i)∈code y := by rw [←same]; exact Finset.mem_image_of_mem (fun a => (a,x a)) (Finset.mem_univ i)
    obtain ⟨z,_,pair⟩ := Finset.mem_image.mp mem
    have e := congrArg Prod.fst pair; change z=i at e; subst z
    exact (congrArg Prod.snd pair).symm
  have cap := Fintype.card_le_of_injective f inj
  have lower : j^q≤(q*j).choose q := by simpa [D,U,Finset.card_powersetCard] using cap
  exact lower.trans (Nat.choose_le_choose _ room)

theorem block_budget (k p q j:ℕ) (hq:0<q) (qp:q≤p) (qk:q≤k) (room:q*j≤k) :
    j^q≤budget k p := (block_choose q j k room).trans (Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hq,le_min qk qp⟩))

theorem log_window_lower (k p t:ℕ) (hp:0<t) (low:t≤p) (large:2^(2*t)≤k) : 2^(t*t)≤budget k p := by
  have tpow : t≤2^t := (Nat.lt_two_pow_self).le
  have fit : t*2^t≤k := (Nat.mul_le_mul_right _ tpow).trans (by rw [show 2*t=t+t by omega,pow_add] at large; exact large)
  rw [pow_mul]
  exact block_budget k p t (2^t) hp low (by nlinarith [Nat.one_le_two_pow (n := t)]) fit

theorem linear_window_lower (k p t:ℕ) (ht:0<t) (low:t≤p) (room:2*t≤k) : 2^t≤budget k p :=
  block_budget k p t 2 ht low (by omega) (by omega)

theorem log_window_upper (k p s:ℕ) (hk:0<k) (cap:k≤2^s) : budget k p≤2^((s+1)*p) := by
  have h := (Nat.le_add_right (budget k p) 1).trans ((budget_le_volume k p).trans (volume_le_polynomial k p hk))
  have pfit : p+1≤2^p := Nat.lt_two_pow_self
  calc
    _ ≤ (p+1)*k^p := h
    _ ≤ 2^p*(2^s)^p := Nat.mul_le_mul pfit (Nat.pow_le_pow_left cap p)
    _ = _ := by rw [←pow_mul,←pow_add]; congr 1; ring

theorem sublinear_window (p:ℕ→ℕ) (small:Tendsto (fun n => (p n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (budget n (p n)+1:ℕ)/n) atTop (𝓝 0) := by
  let q (n:ℕ) := (p n:ℝ)/n
  have hq : Tendsto q atTop (𝓝 0) := small
  have hlim : Tendsto (fun n => Real.binEntropy (q n)) atTop (𝓝 0) := by
    simpa using Real.binEntropy_continuous.continuousAt.tendsto.comp hq
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hq.eventually_le_const (show (0:ℝ)<1/2 by norm_num),eventually_gt_atTop 0] with n half pos
  have pn : 0<(n:ℝ) := by exact_mod_cast pos
  have bound := volume_entropy_le n (p n) (q n) (by dsimp [q]; positivity) half (by simp [q,ne_of_gt pn])
  have le := Real.log_le_log (by positivity : 0<((budget n (p n)+1:ℕ):ℝ))
    ((show ((budget n (p n)+1:ℕ):ℝ)≤volume n (p n) by exact_mod_cast budget_le_volume n (p n)).trans bound)
  rw [Real.log_exp] at le
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) pn.le)]
  exact (div_le_iff₀ pn).mpr (le.trans_eq (mul_comm ..))

end Paper7.NormalBarrier.IPPrecision

#print axioms Paper7.NormalBarrier.IPPrecision.log_window_lower
#print axioms Paper7.NormalBarrier.IPPrecision.sublinear_window
