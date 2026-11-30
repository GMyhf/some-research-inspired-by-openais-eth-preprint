import T2RightModeFeeCutoff
import ModeIntegerRateBridge
import GeneralDegreeCutoff

set_option autoImplicit false
noncomputable section
namespace SharpETH.HighLaunch
open SharpETH.Compact
open SharpETH.ModeBudget (quarterGroups quarterGroups_eq_ceil_root)
open SharpETH.Ordinary (highRoot highRoot_least)
open NativeBucket.Width.NativeModeMetadata
open CanonicalDegrees.Cutoff (ceilRatio ceilRatio_index)
open Filter

private theorem ceilRatio_quarter_le (n m R : Nat) (hn : 1 ≤ n)
    (hm : m ≤ R*n) (J : Nat) (hj : J=quarterGroups n) (jp : 0<J) :
    (ceilRatio m J : ℝ) ≤ ((R:ℝ)+1)*(n:ℝ)^(3/4:ℝ) := by
  let x := (n:ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have x0 : 0 < x := by linarith
  have t : x^(1/4:ℝ) ≤ (J:ℝ) := by
    rw [hj,quarterGroups_eq_ceil_root]
    have sq : Real.sqrt (Real.sqrt (n:ℝ)) = x^(1/4:ℝ) := by
      change Real.sqrt (Real.sqrt x)=_
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul x0.le]
      norm_num
    rw [sq]
    exact Nat.le_ceil _
  have p : 1 ≤ x^(3/4:ℝ) := Real.one_le_rpow hx (by norm_num)
  let U := (R:ℝ)*x^(3/4:ℝ)
  have u0 : 0 ≤ U := by dsimp [U]; positivity
  have cover : m ≤ J*(Nat.ceil U) := by
    have hmx : (m:ℝ) ≤ (R:ℝ)*x := by dsimp [x]; exact_mod_cast hm
    have eq : x^(1/4:ℝ)*x^(3/4:ℝ)=x := by
      rw [←Real.rpow_add x0,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]
    have hreal : (m:ℝ) ≤ (J:ℝ)*(Nat.ceil U : ℝ) := by
      calc
        _ ≤ (R:ℝ)*x := hmx
        _ = (R:ℝ)*(x^(1/4:ℝ)*x^(3/4:ℝ)) := congrArg (fun y:ℝ => (R:ℝ)*y) eq.symm
        _ = x^(1/4:ℝ)*U := by dsimp only [U]; ring
        _ ≤ _ := mul_le_mul t (Nat.le_ceil U) u0 (Nat.cast_nonneg _)
    exact_mod_cast hreal
  have cle : ceilRatio m J ≤ Nat.ceil U :=
    Nat.le_of_not_gt (fun b => (Nat.not_lt_of_ge cover) ((ceilRatio_index jp).mp b))
  calc
    _ ≤ (Nat.ceil U : ℝ) := by exact_mod_cast cle
    _ ≤ U+1 := (Nat.ceil_lt_add_one u0).le
    _ ≤ _ := by dsimp [U,x] at *; nlinarith

private theorem residual_rows_bound (x : BareParityInput) (h : x.scoped.high → Bool) :
    (x.scoped.launch.modeQuery h).rows.length ≤ x.q.rows.length := by
  change ((x.scoped.q.rows.map (x.scoped.launch.row h)).filter
    (fun r => !r.isEmpty)).length ≤ x.q.rows.length
  exact (List.length_filter_le ..).trans (by simp [BareParityInput.scoped,normalizedQuery])

/-- Both physical balanced groups obey the same eventual degree cap,
obtained from source clause count and genuine source-syntax bounds. -/
theorem eventually_actual_group_degree_cap (k B c : Nat) :
    ∀ᶠ n : Nat in atTop, ∀ (x : BareParityInput) (h : x.scoped.high → Bool)
      (a : Environment) (L : Nat),
      x.q.n=n → a.m.a.q=x.scoped.launch.modeQuery h → a.m.a.J=quarterGroups n →
      x.q.rows.length≤6*n → QuerySyntax x.q k L → L≤B*(Nat.clog 2 n)^c →
      ∀ side g, (a.m.group side g (fun _=>false)).totalWidth ≤
        Nat.ceil (((n:ℝ)*SharpETH.officialDensity n)^(9/10:ℝ)) := by
  let C : ℝ := 14*((B:ℝ)*k+1)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have aux := tendsto_natCast_atTop_atTop.eventually (SharpETH.eventually_degree_cutoff C (c+1) hc)
  filter_upwards [aux,eventually_ge_atTop (20:Nat)] with n hd hn
  intro x h a L xn same hj rows syn hl side g
  let t := Nat.clog 2 n
  let z := (n:ℝ)^(3/4:ℝ)
  have t1 : 1 ≤ t := Nat.clog_pos (by decide) (by omega)
  have tr : (1:ℝ) ≤ t := by exact_mod_cast t1
  have zp : 0 ≤ z := by dsimp [z]; positivity
  have hp : 1 ≤ (t:ℝ)^c := one_le_pow₀ tr
  have lk : ((L*k:Nat):ℝ) ≤ ((B:ℝ)*k)*(t:ℝ)^c := by
    have b : L*k≤B*t^c*k := Nat.mul_le_mul_right k hl
    calc
      _ ≤ ((B*t^c*k:Nat):ℝ) := by exact_mod_cast b
      _ = _ := by push_cast; ring
  have root : highRoot t ≤ t := by
    apply highRoot_least
    simpa [pow_two] using Nat.mul_le_mul_right t t1
  have cut0 : (max 1 (6*(L*k)):Nat) ≤ (6*(B*k+1))*t^c := by
    have hB : L*k ≤ B*k*t^c := by
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right k hl
    apply max_le
    · have hh : 1 ≤ t^c := one_le_pow₀ t1
      exact hh.trans (by simpa only [one_mul] using
        Nat.mul_le_mul_right (t^c) (show 1 ≤ 6*(B*k+1) by omega))
    · calc
        _ ≤ 6*(B*k*t^c) := Nat.mul_le_mul_left 6 hB
        _ = (6*(B*k))*t^c := (Nat.mul_assoc ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have cut : ((max 1 (6*(L*k)) * highRoot t:Nat):ℝ) ≤
      6*((B:ℝ)*k+1)*(t:ℝ)^(c+1) := by
    have hbound := Nat.mul_le_mul cut0 root
    calc
      _ ≤ (((6*(B*k+1))*t^c*t:Nat):ℝ) := by exact_mod_cast hbound
      _ = _ := by push_cast; rw [pow_succ]; ring
  have hlk : ((L*k:Nat):ℝ) ≤ ((B:ℝ)*k+1)*(t:ℝ)^(c+1) := by
    apply lk.trans
    rw [pow_succ]
    have hp0 : 0 ≤ (t:ℝ)^c := by positivity
    calc
      _ ≤ (((B:ℝ)*k+1)*(t:ℝ)^c) := mul_le_mul_of_nonneg_right (by linarith) hp0
      _ ≤ _ := by simpa only [mul_assoc] using (le_mul_of_one_le_right (show 0 ≤ (((B:ℝ)*k+1)*(t:ℝ)^c) by positivity) tr)
  have width : ((a.m.group side g (fun _=>false)).totalWidth:ℝ) ≤ C*z*(t:ℝ)^(c+1) := by
    cases side
    · have br : a.m.a.q.rows.length≤6*n := by
        rw [same]
        exact (residual_rows_bound x h).trans rows
      have b : ((leftSourceBucket (a.inp g)).rowsBlock.b:ℝ) ≤ 7*z := by
        change (ceilRatio a.m.a.q.rows.length a.m.a.J : ℝ) ≤ 7*z
        have e := ceilRatio_quarter_le n _ 6 (by omega) br _ hj a.m.a.pos
        norm_num [z] at e ⊢
        exact e
      have w := actual_left_width_by_syntax a g k L (actual_residual_sourceSyntax x h a k L same syn)
      calc
        _ ≤ ((leftSourceBucket (a.inp g)).rowsBlock.b:ℝ)*((L*k:Nat):ℝ) := by exact_mod_cast w
        _ ≤ (7*z)*(((B:ℝ)*k+1)*(t:ℝ)^(c+1)) :=
          mul_le_mul b hlk (Nat.cast_nonneg _) (by positivity)
        _ ≤ _ := by
          dsimp [C]; have hh : 0 ≤ (((B:ℝ)*k+1)*z*(t:ℝ)^(c+1)) := by positivity
          nlinarith
    · have br : a.m.a.q.n≤1*n := by
        rw [same,one_mul,←xn]
        exact mode_query_width x.scoped.launch h
      have b : ((rightSourceBucket (a.inp g)).varsBlock.b:ℝ) ≤ 2*z := by
        change (ceilRatio a.m.a.q.n a.m.a.J : ℝ) ≤ 2*z
        have e := ceilRatio_quarter_le n _ 1 (by omega) br _ hj a.m.a.pos
        norm_num [z] at e ⊢
        exact e
      have w := actual_right_width_by_raw_syntax x h a same g k L 6 (by simpa [xn] using rows) syn
      rw [xn] at w
      calc
        _ ≤ ((rightSourceBucket (a.inp g)).varsBlock.b:ℝ)*
          ((max 1 (6*(L*k))*highRoot t:Nat):ℝ) := by exact_mod_cast w
        _ ≤ (2*z)*(6*((B:ℝ)*k+1)*(t:ℝ)^(c+1)) :=
          mul_le_mul b cut (Nat.cast_nonneg _) (by positivity)
        _ ≤ _ := by
          dsimp [C]; have hh : 0 ≤ (((B:ℝ)*k+1)*z*(t:ℝ)^(c+1)) := by positivity
          nlinarith
  have tl : (t:ℝ) ≤ Real.logb 2 (n:ℝ)+1 := by
    have e : (t:ℝ) = (Nat.ceil (Real.logb 2 (n:ℝ)):ℝ) :=
      congrArg (fun i:Nat => (i:ℝ)) (Real.natCeil_logb_natCast 2 n).symm
    rw [e]
    exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤n by omega)))).le
  have den : 1 ≤ SharpETH.officialDensity n :=
    SharpETH.officialDensity_eventually 1 n (by norm_num; omega)
  have sd : (n:ℝ) ≤ (n:ℝ)*SharpETH.officialDensity n :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast den)
  have hreal := (hd t _ tl width).trans (Real.rpow_le_rpow (Nat.cast_nonneg n) sd (by norm_num))
  exact_mod_cast (hreal.trans (Nat.le_ceil _))

theorem eventually_actual_maximum_cap (k B c : Nat) :
    ∀ᶠ n : Nat in atTop, ∀ (x : BareParityInput) (h : x.scoped.high → Bool)
      (a : Environment) (L : Nat),
      x.q.n=n → a.m.a.q=x.scoped.launch.modeQuery h → a.m.a.J=quarterGroups n →
      x.q.rows.length≤6*n → QuerySyntax x.q k L → L≤B*(Nat.clog 2 n)^c →
      Paper7.NativeDfsActive.History.maximum a.graph ≤
        Nat.ceil (((n:ℝ)*SharpETH.officialDensity n)^(9/10:ℝ)) := by
  filter_upwards [eventually_actual_group_degree_cap k B c] with n hh
  intro x h a L hn hq hJ hr hs hl
  exact actual_maximum_le_group_width a _ (hh x h a L hn hq hJ hr hs hl)

#print axioms eventually_actual_group_degree_cap
#print axioms eventually_actual_maximum_cap
end SharpETH.HighLaunch
