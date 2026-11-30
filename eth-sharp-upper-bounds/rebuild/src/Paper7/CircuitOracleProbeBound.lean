import Paper7.CircuitOracleProbeScale
import Paper7.CircuitOracleProbeSupport

/-! The explicit source recurrence for full recursive oracle-gate
recomputation. The raw-probe exponent keeps the leading geometric
coefficient for every inverse rational width exponent. -/

namespace Paper7.CircuitLanguages.Relativized.Probes
open Hidden CircuitScheme

theorem scheme_support (e : ℕ→ℕ) (z : Word) :
    TreeSub.All (fun a => a.val.length≤z.length) ((scheme e).body z) := by
  change TreeSub.All _ (body e z)
  rw [body]
  split
  · trivial
  · next i found =>
      apply restrict_all _ _ (fun a : Word => a.length≤z.length)
      apply lengths
      rw [←(checked_result _ _ found).1]
      exact file_size i

theorem scheme_depth (e : ℕ→ℕ) (z : Word) :
    Depth.bound ((scheme e).body z)≤2^(width z)*z.length := by
  change Depth.bound (body e z)≤_
  rw [body]
  split
  · exact Nat.zero_le _
  · next i found =>
      have small := file_size i
      rw [(checked_result _ _ found).1] at small
      simp only [width,found,Option.map_some,Option.getD_some]
      exact (restrict_depth _ _).trans ((body_depth i).trans (Nat.mul_le_mul_left _ small))

theorem expanded (e : ℕ→ℕ) (β : ℝ) (hb : 0<β) (widthLaw : ∀i : ℕ,(i:ℝ)≤(e i:ℝ)^β) (q : Word) :
    (Depth.bound ((scheme e).expand q):ℝ)≤(2:ℝ)^potential β (logSize q.length) := by
  induction q using (measure (fun u : Word => u.length)).wf.induction with
  | h q ih =>
    let P := scheme e
    let t := logSize q.length
    have t0 := log_pos q.length
    have base : (1:ℝ)≤2^potential β t := Real.one_le_rpow (by norm_num) (pot_nonneg hb t0)
    rw [Scheme.expand]
    split
    · simpa only [Depth.bound,Nat.cast_zero] using (zero_le_one.trans base)
    · simpa [Depth.bound] using base
    · rename_i z decoded
      have shape : q.length=pad e z := by
        rw [decoded_derived _ _ _ decoded,derived_size _ _ ((scheme e).enough z)]
        rfl
      have square : z.length^2≤q.length := by
        rw [shape,pad]
        have m := Nat.mul_le_mul_left ((z.length+2)^2) (show 1≤2^(e (width z)) from Nat.one_le_two_pow)
        nlinarith only [m,Nat.zero_le z.length]
      have grow : 2^(e (width z))≤q.length := by
        rw [shape,pad]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      have support := scheme_support e z
      have child : TreeSub.All (fun a => (Depth.bound (P.expand a.val):ℝ)≤(2:ℝ)^potential β (t/2)) (P.body z) := by
        apply all_mono _ _ _ support
        intro a small
        have earlier := P.shorter decoded a
        have half := half_log ((Nat.pow_le_pow_left small 2).trans square)
        exact (ih a.val earlier).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (pot_mono hb (log_pos _) half))
      have actual := real_cost (P.body z) (fun a => P.expand a.val) ((2:ℝ)^potential β (t/2)) (by positivity) child
      have available : (width z:ℝ)≤t^β := (widthLaw _).trans (Real.rpow_le_rpow (by positivity) (exp_le_log grow) hb.le)
      have atom := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) available
      rw [Real.rpow_natCast] at atom
      have zlen : z.length≤q.length := by rw [shape]; have := room e z; omega
      have size : (z.length:ℝ)≤(2:ℝ)^t := (show (z.length:ℝ)≤q.length by exact_mod_cast zlen).trans (size_power _)
      have nodes : (Depth.bound (P.body z):ℝ)≤(2:ℝ)^(width z)*(z.length:ℝ) := by exact_mod_cast scheme_depth e z
      have localCost := nodes.trans (mul_le_mul atom size (Nat.cast_nonneg _) (by positivity))
      calc
        _ ≤ _ := actual
        _ ≤ ((2:ℝ)^(t^β)*2^t)*2^potential β (t/2) := mul_le_mul_of_nonneg_right localCost (by positivity)
        _ = _ := by rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_add (by norm_num : (0:ℝ)<2),geometric hb t0]

end Paper7.CircuitLanguages.Relativized.Probes
#print axioms Paper7.CircuitLanguages.Relativized.Probes.expanded
