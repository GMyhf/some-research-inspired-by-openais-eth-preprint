import Paper7.CircuitLanguageExactWidthCNFTransfer
import Paper7.ReductionPublishedBudgets

noncomputable section
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open Filter Asymptotics

def radius (x : ℕ):ℝ:=Real.sqrt (Real.log (x:ℝ)/Real.log 2)
def allowance (w : ℕ):ℝ:=(w:ℝ)*radius w
def candidate (w g : ℕ):ℝ:=((w+g:ℕ):ℝ)/radius (2+w+g)

theorem radius_mono {a b : ℕ} (pos:0<a) (order:a≤b):radius a≤radius b:=by
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast order)) (Real.log_pos (by norm_num : (1:ℝ)<2)).le

theorem saving (g : ℕ→ℕ) (few:(fun w=>(g w:ℝ)) =o[atTop] allowance):
    (fun w=>candidate w (g w)) =o[atTop] (fun w=>(w:ℝ)):=by
  apply IsLittleO.of_bound;intro ε e
  have half:0<ε/2:=by linarith
  have cp:0<Real.log 2:=Real.log_pos (by norm_num)
  have big:∀ᶠw : ℕ in atTop,(2/ε)^2*Real.log 2≤Real.log (w:ℝ):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [few.bound half,big,eventually_ge_atTop 1] with w gates log_ one
  have W:0≤(w:ℝ):=Nat.cast_nonneg _;have G:0≤(g w:ℝ):=Nat.cast_nonneg _
  have line:(2/ε)^2≤Real.log (w:ℝ)/Real.log 2:=(le_div_iff₀ cp).mpr log_
  have positive:0≤Real.log (w:ℝ)/Real.log 2:=(sq_nonneg _).trans line
  have hi:2/ε≤radius w:=by
    have sq:=Real.sq_sqrt positive
    have nn:=Real.sqrt_nonneg (Real.log (w:ℝ)/Real.log 2)
    have frac:0<2/ε:=by positivity
    unfold radius;nlinarith
  have up:radius w≤radius (2+w+g w):=radius_mono (by omega) (by omega)
  have den:0<radius (2+w+g w):=(show 0<2/ε by positivity).trans_le (hi.trans up)
  have one_:1≤(ε/2)*radius (2+w+g w):=by
    have two:2≤radius (2+w+g w)*ε:=(div_le_iff₀ e).mp (hi.trans up);linarith
  have charge:=mul_le_mul_of_nonneg_left one_ W
  have base:0≤(w:ℝ)*radius w:=mul_nonneg W (Real.sqrt_nonneg _)
  simp only [Real.norm_eq_abs,abs_of_nonneg G,abs_of_nonneg base,allowance] at gates
  have adjusted:=mul_le_mul_of_nonneg_left up (mul_nonneg half.le W)
  have args:0≤((w+g w:ℕ):ℝ)/radius (2+w+g w):=div_nonneg (Nat.cast_nonneg _) den.le
  simp only [candidate,Real.norm_eq_abs,abs_of_nonneg args,abs_of_nonneg W]
  apply (div_le_iff₀ den).mpr
  push_cast
  nlinarith

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.saving

