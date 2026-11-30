import Paper7.DenseGridFileUpper
import Paper7.DenseBinaryGridRate

/-! Every fixed power of the true binary incidence/table file length is
eventually smaller than every successful common integral unit-gate trace.
Both the q-ary and the stronger canonical Boolean-port tests are covered
at their respective original precision guards. -/
noncomputable section
namespace Paper7.DenseGridPrice.Physical
open Filter EuclideanCuts BalancedFactors BalancedFactors.Square Grid ProductContraction
open scoped Topology

theorem beats_files (K d b k : ℕ) (p : ℕ→ℕ) (poly : ∀ᶠw in atTop,p w≤K*(w+1)^d) (valid : ∀ᶠw in atTop,b≤p w) :
    ∀ᶠw in atTop,∀ (tables : Keys (gridSide w) w→FinitePrecision.Word (p w)) (T : ℕ),
      rate (edgeWidth w)/128≤logDim (T+1) → ((file (gridSide w) w (p w) b tables).length+1)^k<T+1 := by
  let C:ℝ:=256*((d+9:ℕ)*(k:ℝ)+1)
  have grow:=log_grows.eventually (rate_dominates C (by dsimp [C];positivity))
  filter_upwards [grow,parameters,logarithmic_file K d b p poly valid,eventually_ge_atTop 2] with w price dim size late
  intro tables T force
  let n:=(file (gridSide w) w (p w) b tables).length+1
  have s : logDim n≤(d+9:ℕ)*(w:ℝ):=size tables
  have v : w≤2*edgeWidth w:=dim.2.2.1
  have wpos : (0:ℝ)<w:=by exact_mod_cast (show 0<w by omega)
  have vpos : 0<edgeWidth w:=by linarith
  change C*edgeWidth w≤rate (edgeWidth w) at price
  have kpos : 0≤(d+9:ℕ)*(k:ℝ):=by positivity
  have strict : (k:ℝ)*logDim n<logDim (T+1):=by
    have h:=mul_le_mul_of_nonneg_left s (Nat.cast_nonneg k)
    have lifted:=mul_le_mul_of_nonneg_left v kpos
    dsimp only [C] at price
    nlinarith only [h,lifted,vpos,price,force]
  by_contra! smaller
  have real_ : ((T+1:ℕ):ℝ)≤(n:ℝ)^k:=by exact_mod_cast smaller
  have log_:=Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<(T+1:ℕ)) real_
  rw [Real.logb_pow] at log_
  exact (not_le_of_gt strict) log_

theorem separation (K d b k : ℕ) (hb : 0<b) (p : ℕ→ℕ)
    (poly : ∀ᶠw in atTop,p w≤K*(w+1)^d) (valid : ∀ᶠw in atTop,b≤p w) :
    ∀ᶠw in atTop,
      let n:=gridSide w
      let g:=Checkerboard.graph n
      letI : Nonempty (Edge n) := ⟨cornerEdge n (Nat.zero_lt_succ _) false⟩
      ∀(_prices : Prices (Edge n) (ZMod 2) (EuclideanGaussian.premium (Edge n))) (hw : 1≤w)
        (t : RationalCircuit.Trace (RawPair g.left g.right (Bool⊕Fin (ordinaryColors w))) ℤ)
        (values : Keys n w→FinitePrecision.Word (p w)),
        (b*D n+1≤p w → DenseRuns g.left g.right (p w) b t → ((file n w (p w) b values).length+1)^k<t.length+1) ∧
        (max (b*D n+1) (b+4*w+1)≤p w → DenseBinaryContrast.Runs (bits w hw) g.left g.right (p w) b t →
          ((file n w (p w) b values).length+1)^k<t.length+1) := by
  filter_upwards [dyadic,true_binary,beats_files K d b k p poly valid] with w a c out
  dsimp only
  intro system hw t values
  exact ⟨fun hp runs=>out values t.length (a.2 system b (p w) hb hp t runs),
    fun hp runs=>out values t.length (c hw system b (p w) hb hp t runs)⟩

end Paper7.DenseGridPrice.Physical
#print axioms Paper7.DenseGridPrice.Physical.separation
