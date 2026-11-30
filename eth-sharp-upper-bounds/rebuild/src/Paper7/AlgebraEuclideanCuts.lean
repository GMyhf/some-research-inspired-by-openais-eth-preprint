import EuclideanBudget
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity

/-! Oriented codings of finite multigraphs, the exact cut fiber bound, and
finite binomial summation for the Euclidean wire obstruction. -/

namespace Paper7.EuclideanCuts

open Finset
open scoped BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Each unoriented edge has two endpoints. Parallel edges have distinct indices. -/
def Adj (p : E → Bool → V) (x y : V) : Prop := ∃ e s, p e s=x ∧ p e (!s)=y

def boundary (p : E → Bool → V) (c : V → Bool) : Finset E :=
  Finset.univ.filter fun e => c (p e false) ≠ c (p e true)

omit [DecidableEq E] in
/-- The cut set and the root color recover the whole coloring. -/
theorem boundary_root_injective (p : E → Bool → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) r v) :
    Function.Injective (fun c : V → Bool => (boundary p c, c r)) := by
  intro c d h
  apply GeometryBudget.coloring_determined (Adj p) r conn c d (congrArg Prod.snd h)
  rintro _ _ ⟨e,s,rfl,rfl⟩
  have hh := Finset.ext_iff.mp (congrArg Prod.fst h) e
  simp only [boundary,mem_filter,mem_univ,true_and] at hh
  cases s <;> cases h₁ : c (p e false) <;> cases h₂ : c (p e true) <;>
    cases h₃ : d (p e false) <;> cases h₄ : d (p e true) <;> simp_all

omit [DecidableEq E] in
/-- No more than twice the binomial coefficient for any eligible collection. -/
theorem class_card (p : E → Bool → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) r v)
    (A : Finset (V → Bool)) (k : ℕ) :
    (A.filter (fun c => (boundary p c).card=k)).card ≤ 2*(Fintype.card E).choose k := by
  classical
  let X := A.filter (fun c => (boundary p c).card=k)
  let Y := (Finset.univ : Finset E).powersetCard k
  let f (c : X) : Y × Bool :=
    (⟨boundary p c.1, mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp c.2).2⟩⟩,c.1 r)
  have hi : Function.Injective f := by
    intro c d hh
    apply Subtype.ext
    apply boundary_root_injective p r conn
    exact Prod.ext (congrArg (fun u : Y × Bool => u.1.val) hh) (congrArg (fun u : Y × Bool => u.2) hh)
  simpa [X,Y,Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective f hi

/-- Elementary exponential upper bound for the binomial coefficient. -/
theorem choose_exp (m k : ℕ) (hk : 0<k) :
    ((m.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * m / k)^k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k : 0≤(k:ℝ)) k
  have he : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    calc
      Real.exp (k:ℝ)=Real.exp ((k:ℝ)*1):=congrArg Real.exp (mul_one _).symm
      _=Real.exp 1^k:=Real.exp_nat_mul 1 k
  rw [he] at h
  calc
    _ ≤ (m:ℝ)^k / (k.factorial : ℝ) := Nat.choose_le_pow_div k m
    _ = ((m:ℝ)/k)^k * ((k:ℝ)^k / (k.factorial:ℝ)) := by
      rw [div_pow]; field_simp
    _ ≤ ((m:ℝ)/k)^k * (Real.exp 1)^k := by gcongr
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- The normalized summand after the individual geometric saving. -/
noncomputable def penalty (w δ rankCost : ℝ) (m k : ℕ) : ℝ :=
  (2:ℝ)^(- (max (w * Real.sqrt k - rankCost) 0)^2 / ((m:ℝ)*w*δ))

private theorem penalty_power (w δ rankCost : ℝ) (m k b : ℕ) (hw : 0<w) (hd : 0<δ)
    (hm : 0<m) (hb : b≤k) (hrank : rankCost ≤ w * Real.sqrt b / 2) :
    penalty w δ rankCost m k ≤ ((2:ℝ)^(-w/(4*m*δ)))^k := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hbk : Real.sqrt (b:ℝ) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast hb)
  have hhalf : w*Real.sqrt k/2 ≤ max (w*Real.sqrt k-rankCost) 0 := by
    apply le_trans _ (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_left hbk hw.le]
  have hs := sq_le_sq₀ (by positivity : 0≤w*Real.sqrt k/2) (le_max_right _ _ : 0≤max (w*Real.sqrt k-rankCost) 0)
  have hx := hs.mpr hhalf
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)] at hx
  unfold penalty
  rw [← Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (mul_pos (mul_pos hm' hw) hd)).mpr
  have eq : (-w/(4*(m:ℝ)*δ))*k*((m:ℝ)*w*δ) = -(w^2*k/2^2) := by
    field_simp; ring
  rw [eq]; linarith

private theorem eighth_factor (w δ : ℝ) (m b : ℕ) (hm : 0<m) (hb : 0<b)
    (hd : 0<δ) (hscale : 4*(m:ℝ)*δ*Real.logb 2 (8*Real.exp 1*m/b) ≤ w) :
    (2:ℝ)^(-w/(4*m*δ)) ≤ (8*Real.exp 1*m/b)⁻¹ := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have harg : 0<8*Real.exp 1*m/b := by positivity
  rw [← Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) harg, ← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by positivity : 0<4*(m:ℝ)*δ)).mpr
  linarith

omit [DecidableEq E] in
/-- The eligible cut class of size `k` contributes at most twice `8⁻ᵏ`. -/
theorem class_penalty (p : E → Bool → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) r v)
    (A : Finset (V → Bool)) (w δ rankCost : ℝ) (b k : ℕ)
    (hw : 0<w) (hd : 0<δ) (hm : 0<Fintype.card E) (hb : 0<b) (hbk : b≤k)
    (hrank : rankCost ≤ w*Real.sqrt b/2)
    (hscale : 4*(Fintype.card E:ℝ)*δ*Real.logb 2 (8*Real.exp 1*Fintype.card E/b) ≤ w) :
    ((A.filter (fun c => (boundary p c).card=k)).card:ℝ) * penalty w δ rankCost (Fintype.card E) k
      ≤ 2*(1/8:ℝ)^k := by
  let m := Fintype.card E
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hk : 0<k := lt_of_lt_of_le hb hbk
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hcard : ((A.filter (fun c => (boundary p c).card=k)).card:ℝ) ≤ 2*(m.choose k:ℝ) := by
    exact_mod_cast class_card p r conn A k
  have hbin := choose_exp m k hk
  have hpen := penalty_power w δ rankCost m k b hw hd hm hbk hrank
  have hfactor := eighth_factor w δ m b hm hb hd hscale
  have hbase : (Real.exp 1*m/k)*(2:ℝ)^(-w/(4*m*δ)) ≤ 1/8 := by
    calc
      _ ≤ (Real.exp 1*m/k)*(8*Real.exp 1*m/b)⁻¹ := by gcongr
      _ = (b:ℝ)/(8*k) := by field_simp [ne_of_gt (Real.exp_pos 1)]
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity)).mpr
        have hh : (b:ℝ)≤k := by exact_mod_cast hbk
        linarith
  calc
    _ ≤ (2*(Real.exp 1*m/k)^k) * ((2:ℝ)^(-w/(4*m*δ)))^k := by
      apply mul_le_mul (hcard.trans (by linarith)) hpen (by unfold penalty; positivity) (by positivity)
    _ = 2*((Real.exp 1*m/k)*(2:ℝ)^(-w/(4*m*δ)))^k := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

private theorem geometric_sum (m : ℕ) : (∑ i ∈ Finset.range m, (1/8:ℝ)^(i+1)) ≤ 1/7 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ _ ( _ + 1), ← Finset.sum_mul]
    linarith

omit [DecidableEq E] in
/-- The full cut-multiplicity obstruction. The hypothesis `one_le` is the finite
price inequality for the full independent-wire target, with one summand per coloring. -/
theorem rank_obstruction (p : E → Bool → V) (r : V)
    (conn : ∀ v, Relation.ReflTransGen (Adj p) r v)
    (A : Finset (V → Bool)) (w δ rankCost : ℝ) (b : ℕ)
    (hw : 0<w) (hd : 0<δ) (hm : 0<Fintype.card E) (hb : 0<b)
    (eligible : ∀ c ∈ A, b≤(boundary p c).card)
    (hscale : 4*(Fintype.card E:ℝ)*δ*Real.logb 2 (8*Real.exp 1*Fintype.card E/b) ≤ w)
    (one_le : 1 ≤ ∑ c ∈ A, penalty w δ rankCost (Fintype.card E) (boundary p c).card) :
    w*Real.sqrt b/2 < rankCost := by
  classical
  by_contra! hrank
  let m := Fintype.card E
  let n (c : V → Bool) := (boundary p c).card
  have hn (c) (hc : c∈A) : n c-1 ∈ Finset.range m := by
    have hs : n c ≤ m := card_le_univ _
    have he := eligible c hc
    simp only [Finset.mem_range]
    change b≤n c at he
    omega
  have hsplit := Finset.sum_fiberwise_of_maps_to hn (fun c => penalty w δ rankCost m (n c))
  have group (i : ℕ) : (∑ c ∈ A.filter (fun c => n c-1=i), penalty w δ rankCost m (n c))
      ≤ 2*(1/8:ℝ)^(i+1) := by
    have setEq : A.filter (fun c => n c-1=i) = A.filter (fun c => n c=i+1) := by
      ext c
      simp only [mem_filter]
      constructor <;> rintro ⟨hc,h⟩ <;> refine ⟨hc,?_⟩ <;> have he : b ≤ n c := eligible c hc <;> omega
    rw [setEq]
    by_cases hbk : b ≤ i+1
    · calc
        _ = ((A.filter (fun c => n c=i+1)).card:ℝ)*penalty w δ rankCost m (i+1) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun c hc => congrArg (penalty w δ rankCost m) (mem_filter.mp hc).2
        _ ≤ _ := class_penalty p r conn A w δ rankCost b _ hw hd hm hb hbk hrank hscale
    · have hem : A.filter (fun c => n c=i+1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro c hc
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hc
        exact hbk (h₂ ▸ eligible c h₁)
      rw [hem,sum_empty]; positivity
  have tot := (hsplit.symm.le.trans (sum_le_sum (fun i _ => group i)))
  rw [← Finset.mul_sum] at tot
  have hge := geometric_sum m
  change 1≤∑ c ∈ A, penalty w δ rankCost m (n c) at one_le
  linarith

#print axioms boundary_root_injective
#print axioms class_card
#print axioms choose_exp
#print axioms class_penalty
#print axioms rank_obstruction

end Paper7.EuclideanCuts
