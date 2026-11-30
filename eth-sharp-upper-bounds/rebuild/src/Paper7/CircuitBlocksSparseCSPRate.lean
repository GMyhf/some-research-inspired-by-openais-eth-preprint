import Paper7.CircuitBlocksSparseCSPPins
import Paper7.CircuitBlocksRate
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Monotonicity in the genuine number of edges and the explicit uniform
constant for sparse incidence families, including the zero-edge instance. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Real Filter Asymptotics Boundary
open scoped Topology

def rate (w k : ℝ) := w/Real.sqrt (Real.logb 2 (2+w/k))

theorem log_scale {s t : ℝ} (ht : 0≤t) (hs : 1≤s) :
    Real.logb 2 (2+s*t) ≤ s * Real.logb 2 (2+t) := by
  let a := 2+t
  let b := 2+s*t
  have ha : 0<a := by dsimp [a]; linarith
  have hs0 : 0≤s := le_trans (by norm_num) hs
  have hb : 0<b := by dsimp [b]; positivity
  have q := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at q
  have base := Real.one_sub_inv_le_log_of_pos ha
  have ti : t/a≤Real.log a := by
    apply le_trans _ base
    rw [le_sub_iff_add_le,inv_eq_one_div,← add_div,div_le_one ha]
    dsimp [a];linarith
  have split : b/a-1=(s-1)*(t/a) := by dsimp [b,a];field_simp;ring
  rw [split] at q
  have d := mul_le_mul_of_nonneg_left ti (sub_nonneg.mpr hs)
  have log_le : Real.log b≤s*Real.log a := by linarith
  unfold Real.logb
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right log_le (Real.log_pos (by norm_num)).le

theorem rate_mono {x y a : ℝ} (hx : 0≤x) (ordered : x≤y) (ha : 0<a) : rate x a≤rate y a := by
  by_cases zero : x=0
  · simp only [zero,rate,zero_div];exact div_nonneg (zero ▸ ordered) (Real.sqrt_nonneg _)
  have xp : 0<x := lt_of_le_of_ne hx (Ne.symm zero)
  let s := y/x
  have hs : 1≤s := (one_le_div xp).2 ordered
  have scaled : s*x=y := div_mul_cancel₀ y zero
  let L := Real.logb 2 (2+x/a)
  let K := Real.logb 2 (2+y/a)
  have lp : 0<L := Real.logb_pos (by norm_num) (by have := div_nonneg hx ha.le;linarith)
  have kp : 0<K := Real.logb_pos (by norm_num) (by have := div_nonneg (hx.trans ordered) ha.le;linarith)
  have logs : K≤s*L := by
    have z:=log_scale (div_nonneg hx ha.le) hs
    rw [←mul_div_assoc,scaled] at z;exact z
  have r : Real.sqrt K≤s*Real.sqrt L := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt kp.le,Real.sq_sqrt lp.le]
    exact logs.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0≤s)]) lp.le)
  change x/Real.sqrt L≤y/Real.sqrt K
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr lp) (Real.sqrt_pos.mpr kp)]
  calc
    x*Real.sqrt K≤x*(s*Real.sqrt L):=mul_le_mul_of_nonneg_left r hx
    _=y*Real.sqrt L:=by rw [←mul_assoc,mul_comm x,scaled]

theorem normalized {w M d k : ℕ} (C : ℝ) (nonneg : 0≤C) (positive : 0<d)
    (edges : (M:ℝ)≤8*C*w) (degree : d≤max k 3) :
    CircuitBlocks.fee M d≤(8*C+3)*rate w (max 1 (k:ℝ)) := by
  let A:=8*C+3
  let b:=max 1 (k:ℝ)
  have A3 : 3≤A := by dsimp [A];linarith
  have b1 : 1≤b := le_max_left ..
  have bpos : 0<b := by linarith
  have dpos : 0<(d:ℝ) := by exact_mod_cast positive
  have dr : (d:ℝ)≤max (k:ℝ) 3 := by exact_mod_cast degree
  have dscale : (d:ℝ)≤A*b := by
    apply dr.trans;apply max_le
    · exact (le_max_right 1 (k:ℝ)).trans (le_mul_of_one_le_left (by linarith:b≥0) (by linarith))
    · exact A3.trans (le_mul_of_one_le_right (by linarith) b1)
  have ww : 0≤(w:ℝ) := by positivity
  have mass : (M:ℝ)≤A*w := edges.trans (mul_le_mul_of_nonneg_right (by dsimp [A];linarith) ww)
  have ratio : (w:ℝ)/b≤(A*w)/d := by
    rw [div_le_div_iff₀ bpos dpos]
    calc (w:ℝ)*d≤w*(A*b):=mul_le_mul_of_nonneg_left dscale ww
         _=A*w*b:=by ring
  have l : 0<Real.logb 2 (2+(w:ℝ)/b) := Real.logb_pos (by norm_num) (by have := div_nonneg ww bpos.le;linarith)
  have den := Real.sqrt_le_sqrt (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by have := div_nonneg ww bpos.le;linarith : 0<2+(w:ℝ)/b) (add_le_add_left ratio 2))
  have eq : CircuitBlocks.fee M d=rate M d := by by_cases m:M=0 <;> simp [CircuitBlocks.fee,rate,m]
  rw [eq]
  apply (rate_mono (Nat.cast_nonneg _) mass dpos).trans
  change A*(w:ℝ)/_≤A*((w:ℝ)/_)
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) ww) (Real.sqrt_pos.mpr l) den

theorem sparse_price (x : Shape) (C : ℝ) (hc : 0≤C) (k : ℕ) (sparse : (x.I:ℝ)≤C*x.w)
    (bound : ∀j,(x.scope j).length≤k) :
    CircuitBlocks.fee x.partition.M (Monomial.SourceGraph.degree x.partition.data) ≤
      (8*C+3)*rate x.w (max 1 (k:ℝ)) := by
  obtain ⟨m,d⟩ := geometry x k bound
  have cast : (x.partition.M:ℝ) ≤ 8*(x.I:ℝ) := by exact_mod_cast m
  exact normalized C hc (Nat.zero_lt_one.trans_le (Nat.le_max_left ..)) (by nlinarith only [cast,sparse]) d

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.rate_mono
#print axioms Paper7.CircuitBlocks.SparseCSP.sparse_price
