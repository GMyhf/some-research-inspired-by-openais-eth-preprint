import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Gaussian quantity for the crosspolytope is evaluated under the actual
product measure. Its upper bound needs no assumption about a numerical oracle. -/

namespace Paper7.EuclideanGaussian

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

variable (E : Type*) [Fintype E] [Nonempty E]

noncomputable def law := Measure.pi (fun _ : E => gaussianReal 0 1)

noncomputable def peak (x : E → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun e => |x e|)

noncomputable def premium : ℝ := Real.sqrt (2*Real.pi) * ∫ x,peak E x ∂law E

omit [Nonempty E] in
private theorem coord_int (e : E) : Integrable (fun x : E → ℝ => x e) (law E) := by
  have h := (memLp_id_gaussianReal' (μ:=0) (v:=1) 1 (by simp)).integrable (by simp)
  exact (measurePreserving_eval (fun _ : E => gaussianReal 0 1) e).integrable_comp_of_integrable h

private theorem peak_int : Integrable (peak E) (law E) := by
  have all (s : Finset E) (hs : s.Nonempty) : Integrable (fun x : E → ℝ => s.sup' hs (fun e => |x e|)) (law E) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton e => simpa using (coord_int E e).abs
    | cons e s _ hs ih => simp_rw [Finset.sup'_cons hs]; exact (coord_int E e).abs.sup ih
  exact all Finset.univ Finset.univ_nonempty

omit [Nonempty E] in
private theorem exp_int (t : ℝ) (e : E) : Integrable (fun x : E → ℝ => Real.exp (t*x e)) (law E) :=
  (measurePreserving_eval (fun _ : E => gaussianReal 0 1) e).integrable_comp_of_integrable
    (integrable_exp_mul_gaussianReal (μ:=0) (v:=1) t)

omit [Nonempty E] in
private theorem moment (t : ℝ) (e : E) : (∫ x : E → ℝ, Real.exp (t*x e) ∂law E) = Real.exp (t^2/2) := by
  simpa [mgf] using mgf_gaussianReal (μ:=0) (v:=1)
    (measurePreserving_eval (fun _ : E => gaussianReal 0 1) e).map_eq t

/-- Logarithmic maximal bound for the mean of the signed normal coordinates. -/
theorem expectation_bound : (∫ x,peak E x ∂law E) ≤ Real.sqrt (2*Real.log (2*(Fintype.card E:ℝ))) := by
  classical
  letI : IsProbabilityMeasure (law E) := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : E => gaussianReal 0 1)))
  let m : ℝ := Fintype.card E
  have hm : 1≤m := by change (1:ℝ)≤Fintype.card E; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_pos (α:=E)).ne'
  let g := Real.log (2*m)
  have hg : 0<g := Real.log_pos (by linarith)
  let t := Real.sqrt (2*g)
  have ht : 0<t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t^2=2*g := Real.sq_sqrt (by positivity)
  let u := ∫ x,peak E x ∂law E
  let aux (e : E) (x : E → ℝ) := Real.exp (t*x e)+Real.exp (-t*x e)
  have auxInt (e : E) : Integrable (aux e) (law E) := (exp_int E t e).add (exp_int E (-t) e)
  let total (x : E → ℝ) := ∑ e,aux e x
  have totalInt : Integrable total (law E) := integrable_finset_sum Finset.univ (fun e _ => auxInt e)
  have dom (x : E → ℝ) : Real.exp (t*peak E x)≤total x := by
    obtain ⟨e,_,he⟩ := Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty (fun e : E => |x e|)
    change Real.exp (t*Finset.univ.sup' _ _) ≤ _
    rw [he]
    apply le_trans _ (single_le_sum (f:=fun i => aux i x) (fun _ _ => by dsimp [aux]; positivity) (mem_univ e))
    by_cases h : 0≤x e
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg (lt_of_not_ge h),mul_neg,←neg_mul]; exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have point (x : E → ℝ) : 1+t*(peak E x-u)≤Real.exp (-t*u)*total x := by
    calc
      _ ≤ Real.exp (t*(peak E x-u)) := by linarith [Real.add_one_le_exp (t*(peak E x-u))]
      _ = Real.exp (-t*u)*Real.exp (t*peak E x) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (dom x) (Real.exp_nonneg _)
  have hpInt := peak_int E
  have leftInt : Integrable (fun x => 1+t*(peak E x-u)) (law E) :=
    (integrable_const 1).add ((hpInt.sub (integrable_const u)).const_mul t)
  have totals : (∫ x,total x ∂law E)=2*m*Real.exp (t^2/2) := by
    rw [show (∫ x,total x ∂law E)=∑ e,∫x,aux e x ∂law E from integral_finset_sum _ (fun e _ => auxInt e)]
    have part (e : E) : (∫x,aux e x ∂law E)=Real.exp (t^2/2)+Real.exp (t^2/2) := by
      rw [show (∫x,aux e x ∂law E)=_ from integral_add (exp_int E t e) (exp_int E (-t) e),moment,moment,neg_sq]
    simp_rw [part]; simp [m]; ring
  have hb := integral_mono leftInt (totalInt.const_mul (Real.exp (-t*u))) point
  have hi : Integrable (fun x => t*(peak E x-u)) (law E) := (hpInt.sub (integrable_const u)).const_mul t
  rw [integral_add (f:=fun _ => (1:ℝ)) (g:=fun x => t*(peak E x-u)) (integrable_const 1) hi,integral_const_mul,
    integral_sub (f:=peak E) (g:=fun _ => u) hpInt (integrable_const u),integral_const_mul,totals] at hb
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at hb
  change 1+t*(u-u) ≤ Real.exp (-t*u)*(2*m*Real.exp (t^2/2)) at hb
  rw [sub_self,mul_zero,add_zero,neg_mul,Real.exp_neg] at hb
  have h := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (t*u))
  rw [mul_one,← mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul] at h
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at hlog
  change t*u ≤ g+t^2/2 at hlog
  change u≤t
  apply (le_of_not_gt ?_)
  intro hgt
  nlinarith [mul_pos ht (sub_pos.mpr hgt)]

/-- A nonempty axis set has strictly positive normalized Gaussian width. -/
theorem premium_pos : 0<premium E := by
  classical
  let ν := gaussianReal 0 1
  letI : NoAtoms ν := noAtoms_gaussianReal (by norm_num : (1:NNReal)≠0)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  let e : E := Classical.choice inferInstance
  have hp := measurePreserving_eval (fun _ : E => gaussianReal 0 1) e
  have hI : Integrable (fun x : ℝ => |x|) ν :=
    ((memLp_id_gaussianReal' (μ:=0) (v:=1) 1 (by simp)).integrable (by simp)).abs
  have hpos : 0<∫ x : ℝ,|x| ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun x : ℝ => abs_nonneg x) hI).mpr
    have he : Function.support (fun x : ℝ => |x|)=({0}ᶜ : Set ℝ) := by ext x; simp [Function.mem_support]
    rw [he,measure_compl (measurableSet_singleton 0) (by simp),measure_singleton,tsub_zero,measure_univ]; norm_num
  have same : (∫ x : E → ℝ,|x e| ∂law E)=∫ y : ℝ,|y| ∂ν := by
    change (∫ x : E → ℝ,|x e| ∂law E)=∫ y : ℝ,|y| ∂gaussianReal 0 1
    rw [←hp.map_eq]; exact (integral_map hp.measurable.aemeasurable (by fun_prop : AEStronglyMeasurable (fun y : ℝ => |y|) _)).symm
  apply mul_pos (Real.sqrt_pos.mpr (by positivity))
  apply hpos.trans_le
  rw [←same]
  exact integral_mono (coord_int E e).abs (peak_int E) (fun x => Finset.le_sup' (fun i : E => |x i|) (mem_univ e))

/-- The crosspolytope's normalized Gaussian width obeys the source constant. -/
theorem premium_upper : premium E ≤ 2*Real.sqrt (Real.pi*Real.log (2*(Fintype.card E:ℝ))) := by
  apply (mul_le_mul_of_nonneg_left (expectation_bound E) (Real.sqrt_nonneg _)).trans_eq
  rw [←Real.sqrt_mul (by positivity),show 2*Real.pi*(2*Real.log (2*(Fintype.card E:ℝ)))=
    4*(Real.pi*Real.log (2*(Fintype.card E:ℝ))) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  congr 1
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)


#print axioms premium_pos
#print axioms expectation_bound
#print axioms premium_upper

end Paper7.EuclideanGaussian
