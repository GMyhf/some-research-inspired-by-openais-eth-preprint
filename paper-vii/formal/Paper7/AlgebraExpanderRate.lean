import Paper7.AlgebraEuclideanGridRate

/-! The bounded-degree expanding graph corollary on an actual dyadic
alphabet schedule. Constants depend only on the edge density bound and the
balanced expansion constant. -/

namespace Paper7.BalancedFactors.Expansion

open EuclideanCuts EuclideanGaussian Real Finset
open scoped BigOperators

noncomputable def cost (A κ : ℝ) :=
  max 1 (8*A*Real.sqrt (Real.pi*(Real.log (2*A)+1))*Real.logb 2 (8*Real.exp 1*A/κ))
noncomputable def exponent (A κ : ℝ) (d : ℕ) :=
  ⌈cost A κ*d*Real.sqrt (Square.logarithm d)⌉₊
noncomputable def alphabet (A κ : ℝ) (d : ℕ) := 2^exponent A κ d

private theorem log_positive {d : ℕ} : 1≤Square.logarithm d := by
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
    (show (2:ℝ)≤2+d by linarith [Nat.cast_nonneg d (α:=ℝ)])
  simpa [Square.logarithm] using hh

theorem parameters {A κ : ℝ} {d : ℕ} (hd : 1≤d) :
    (2≤alphabet A κ d) ∧ (d:ℝ)≤logDim (alphabet A κ d) ∧
    cost A κ*d*Real.sqrt (Square.logarithm d)≤logDim (alphabet A κ d) ∧
    logDim (alphabet A κ d)≤(cost A κ+1)*d*Real.sqrt (Square.logarithm d) := by
  let x := (d:ℝ)*Real.sqrt (Square.logarithm d)
  have h1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hs : 1≤Real.sqrt (Square.logarithm d) := by simpa using Real.sqrt_le_sqrt (log_positive (d:=d))
  have hX : (d:ℝ)≤x := by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d : (0:ℝ)≤d)]
  have hc : 1≤cost A κ := le_max_left _ _
  have hw : logDim (alphabet A κ d)=(exponent A κ d:ℝ) := by
    simp [logDim,alphabet,Real.logb_pow]
  have hlow := Nat.le_ceil (cost A κ*d*Real.sqrt (Square.logarithm d))
  have hpos : 0≤cost A κ*d*Real.sqrt (Square.logarithm d) := by positivity
  have hu := Nat.ceil_lt_add_one hpos
  change cost A κ*d*Real.sqrt (Square.logarithm d)≤(exponent A κ d:ℝ) at hlow
  change (exponent A κ d:ℝ)<cost A κ*d*Real.sqrt (Square.logarithm d)+1 at hu
  have hw1 : (d:ℝ)≤(exponent A κ d:ℝ) := by
    rw [mul_assoc] at hlow
    change cost A κ*x≤_ at hlow
    nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : 0≤x)]
  have hn : 1≤exponent A κ d := by exact_mod_cast h1.trans hw1
  refine ⟨(show 2^1≤2^(exponent A κ d) from Nat.pow_le_pow_right (by decide) hn),hw ▸ hw1,hw ▸ hlow,?_⟩
  rw [hw]
  dsimp only [x] at hX
  nlinarith

private theorem scale {A κ : ℝ} {m d b : ℕ} (hA : 1≤A) (hk : 0<κ) (hkA0 : κ≤A) (hd : 1≤d)
    (hm : 0<m) (hb : 0<b) {δ : ℝ} (hδ : 0≤δ) (hgauss : δ≤2*Real.sqrt (Real.pi*Real.log (2*m)))
    (edges : (m:ℝ)≤A*d) (cuts : κ*d≤b) :
    4*m*δ*Real.logb 2 (8*Real.exp 1*m/b) ≤ logDim (alphabet A κ d) := by
  let L := Square.logarithm d
  have hL : 1≤L := log_positive
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hA0 : 0<A := by linarith
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  have hb0 : (0:ℝ)<b := by exact_mod_cast hb
  have hkA : κ≤A*(b:ℝ)/(m:ℝ) := by
    apply (le_div_iff₀ hm0).mpr
    nlinarith [mul_le_mul_of_nonneg_left edges hk.le,mul_le_mul_of_nonneg_left cuts hA0.le]
  have larg : Real.logb 2 (8*Real.exp 1*m/b)≤Real.logb 2 (8*Real.exp 1*A/κ) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    apply (div_le_div_iff₀ hb0 hk).mpr
    have hh := (le_div_iff₀ hm0).mp hkA
    nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0≤8*Real.exp 1)]
  have logPos : 0≤Real.logb 2 (8*Real.exp 1*A/κ) := by
    apply Real.logb_nonneg (by norm_num)
    apply (le_div_iff₀ hk).mpr
    nlinarith [mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ)≤1)) hA0.le]
  have harg : 0≤Real.log (2*A) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2*m)≤(Real.log (2*A)+1)*L := by
    have h := Real.log_le_log (by positivity : 0<2*(m:ℝ)) (show 2*(m:ℝ)≤(2*A)*(2+d) by nlinarith)
    rw [Real.log_mul (by positivity : 2*A≠0) (by positivity : (2:ℝ)+d≠0)] at h
    have hL2 : Real.log ((2:ℝ)+d)=L*Real.log 2 := by
      dsimp only [L,Square.logarithm,Real.logb]; field_simp
    have hl2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    rw [hL2] at h
    nlinarith [mul_le_mul_of_nonneg_left hL harg,mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤L)]
  have hδ' : δ≤2*Real.sqrt (Real.pi*(Real.log (2*A)+1))*Real.sqrt L := by
    apply hgauss.trans
    have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog Real.pi_pos.le)
    rw [←mul_assoc,Real.sqrt_mul (by positivity : 0≤Real.pi*(Real.log (2*A)+1))] at hh
    nlinarith
  calc
    _ ≤ 4*m*δ*Real.logb 2 (8*Real.exp 1*A/κ) := mul_le_mul_of_nonneg_left larg (by positivity)
    _ ≤ 4*(A*d)*(2*Real.sqrt (Real.pi*(Real.log (2*A)+1))*Real.sqrt L)*Real.logb 2 (8*Real.exp 1*A/κ) := by gcongr
    _ = (8*A*Real.sqrt (Real.pi*(Real.log (2*A)+1))*Real.logb 2 (8*Real.exp 1*A/κ))*d*Real.sqrt L := by ring
    _ ≤ cost A κ*d*Real.sqrt L := by gcongr; exact le_max_right _ _
    _ ≤ _ := (parameters (A:=A) (κ:=κ) hd).2.2.1

/-- The full connected expanding family, for every finite graph with the
named edge density and balanced-cut expansion. The alphabet is selected
by the explicit dyadic schedule and the input is the actual graph polynomial. -/
theorem circuit_rate {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E] [Field K]
    (p : E → Bool → V) (root : V) (conn : ∀v,Relation.ReflTransGen (Adj p) root v)
    (A κ : ℝ) (hA : 1≤A) (hk : 0<κ) (hkA : κ≤A) (b : ℕ) (hb : 0<b)
    (hd : 16≤Fintype.card V) (edges : (Fintype.card E:ℝ)≤A*Fintype.card V)
    (cuts : κ*Fintype.card V≤b) (expand : ∀U∈eligible V (Fintype.card V),b≤(boundary p (color U)).card)
    (s : ℕ) (system : Prices E K (premium E))
    (hT : let q := alphabet A κ (Fintype.card V)
          Border (binaryOutputs (SlotVar p (fun _ => q)) K (Fintype.card V) s)
            (coefficients (Fintype.card V) (graphPolynomial p (fun _ => q)))) :
    let w := logDim (alphabet A κ (Fintype.card V))
    w^(3/2:ℝ) ≤ 4*Real.sqrt ((cost A κ+1)/κ)*(Square.logarithm w)^(1/4:ℝ)*logDim (s+1) := by
  let d := Fintype.card V
  let q := alphabet A κ d
  let w := logDim q
  let C := cost A κ
  have hd1 : 1≤d := by dsimp [d]; omega
  have hp := parameters (A:=A) (κ:=κ) hd1
  have hd16 : (16:ℝ)≤d := by exact_mod_cast hd
  have hwd : (d:ℝ)≤w := hp.2.1
  have hw0 : 0<w := by linarith
  have hC : 1≤C := le_max_left _ _
  have hL : 0<Square.logarithm w := Real.logb_pos (by norm_num) (by linarith)
  have hδ := premium_pos E
  have condition := scale hA hk hkA hd1 Fintype.card_pos hb hδ.le (premium_upper E) edges cuts
  have rank := graph_obstruction system hδ p root conn (by omega) q s b hp.1 Fintype.card_pos hb expand condition hT
  change w*Real.sqrt b/2 < logDim (3*s+1) at rank
  have upper : logDim (3*s+1) ≤ 2+logDim (s+1) := by
    have hh : ((3*s+1:ℕ):ℝ)≤4*((s+1:ℕ):ℝ) := by push_cast; linarith
    apply (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hh).trans_eq
    rw [Real.logb_mul (by norm_num) (by positivity)]
    change _=2+Real.logb 2 _
    congr 1
    rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]; norm_num
  have sb : 1≤Real.sqrt b := by
    have hh : (1:ℝ)≤b := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hb.ne')
    simpa using Real.sqrt_le_sqrt hh
  have product : w*Real.sqrt b ≤ 4*logDim (s+1) := by
    nlinarith [mul_le_mul_of_nonneg_left sb hw0.le]
  have hlog : Square.logarithm d≤Square.logarithm w := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hwin : w≤(C+1)*d*Real.sqrt (Square.logarithm w) :=
    hp.2.2.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (by positivity))
  have hfrac : w≤((C+1)/κ)*b*Real.sqrt (Square.logarithm w) := by
    apply hwin.trans
    have h : (d:ℝ)≤b/κ := (le_div_iff₀ hk).mpr (by simpa [mul_comm,d] using cuts)
    have lhs : (C+1)*(d:ℝ)≤((C+1)/κ)*b := by
      calc _ ≤ (C+1)*(b/κ) := mul_le_mul_of_nonneg_left h (by linarith)
           _ = _ := by ring
    exact mul_le_mul_of_nonneg_right lhs (Real.sqrt_nonneg _)
  let f := Real.sqrt ((C+1)/κ)*(Square.logarithm w)^(1/4:ℝ)
  have hf : 0≤f := by dsimp [f]; positivity
  have hratio : 0≤(C+1)/κ := by positivity
  have hf2 : f^2=((C+1)/κ)*Real.sqrt (Square.logarithm w) := by
    dsimp only [f]; rw [mul_pow,Real.sq_sqrt hratio,←Real.rpow_mul_natCast hL.le,Real.sqrt_eq_rpow]; norm_num
  have rootbound : Real.sqrt w≤f*Real.sqrt b := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hw0.le,mul_pow,hf2,Real.sq_sqrt (Nat.cast_nonneg b)]
    nlinarith
  change w^(3/2:ℝ)≤4*Real.sqrt ((C+1)/κ)*(Square.logarithm w)^(1/4:ℝ)*logDim (s+1)
  rw [show w^(3/2:ℝ)=w*Real.sqrt w by rw [Real.sqrt_eq_rpow,←Real.rpow_one_add' hw0.le (by norm_num : 1+(1:ℝ)/2≠0)]; norm_num]
  have h1 := mul_le_mul_of_nonneg_left rootbound hw0.le
  have h2 := mul_le_mul_of_nonneg_left product hf
  change _≤4*Real.sqrt ((C+1)/κ)*(Square.logarithm w)^(1/4:ℝ)*logDim (s+1)
  dsimp only [f] at h1 h2
  nlinarith

#print axioms parameters
#print axioms circuit_rate

end Paper7.BalancedFactors.Expansion
