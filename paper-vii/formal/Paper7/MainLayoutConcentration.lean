import Paper7.MainLayoutTail
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! A finite Hoeffding bound for the actual omitted character rows,
including the exact signed-site probability derived by counting pairs.
The Bernoulli moment bound is mathlib's proven Hoeffding lemma; the
binomial expansion, tilting and conversion to integer row counts follow here. -/

namespace Paper7.MainLayout
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

noncomputable def mass (Q:ℕ) (p:ℝ) (j:ℕ) : ℝ :=
  (Q.choose j:ℝ)*p^j*(1-p)^(Q-j)

noncomputable def centered (p t:ℝ) := p*Real.exp (t*(1-p))+(1-p)*Real.exp (-t*p)

theorem bernoulli_centered {p:ℝ} (hp:0≤p) (h1:p≤1) (t:ℝ) : centered p t≤Real.exp (t^2/8) := by
  let a : ℝ≥0 := ⟨p,hp⟩
  have a1 : a≤1 := h1
  let μ := (PMF.bernoulli a a1).toMeasure
  let X (b:Bool) : ℝ := cond b 1 0
  have int : ∫b,X b ∂μ=p := PMF.bernoulli_expectation a1
  have bound := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1)
    (Measurable.of_discrete.aemeasurable) (ae_of_all _ (fun b => by cases b <;> norm_num [X]))
  rw [int] at bound
  have val := bound.mgf_le t
  rw [mgf,PMF.integral_eq_sum] at val
  simp [X,PMF.bernoulli_apply,a,NNReal.coe_sub a1,centered,sub_eq_add_neg,
    mul_comm,add_comm] at val ⊢
  convert val using 1
  congr 1
  ring

theorem sum_mgf (Q:ℕ) (p t:ℝ) :
    (∑j∈Finset.range (Q+1),mass Q p j*Real.exp (t*(j-Q*p)))=(centered p t)^Q := by
  rw [centered,add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j≤Q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have split : t*((j:ℝ)-Q*p)=j*(t*(1-p))+(Q-j:ℕ)*(-t*p) := by
    rw [Nat.cast_sub le]
    ring
  rw [split,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  simp only [mass,mul_pow]
  ring

theorem binomial_concentration (Q:ℕ) (q:0<Q) (p u:ℝ) (h0:0≤p) (h1:p≤1) (u0:0≤u)
    (s:Finset ℕ) (sub:s⊆Finset.range (Q+1)) (outside:∀j∈s,u≤|j-Q*p|) :
    (∑j∈s,mass Q p j)≤2*Real.exp (-2*u^2/Q) := by
  let t := 4*u/Q
  have qr : (0:ℝ)<Q := by exact_mod_cast q
  have t0 : 0≤t := by dsimp [t]; positivity
  have pbar : 0≤1-p := sub_nonneg.mpr h1
  let W (j:ℕ) := mass Q p j*(Real.exp (t*(j-Q*p))+Real.exp ((-t)*(j-Q*p)))
  have pos (j:ℕ) : 0≤mass Q p j := by unfold mass; positivity
  have paid (j:ℕ) (hit:j∈s) : mass Q p j*Real.exp (t*u)≤W j := by
    apply mul_le_mul_of_nonneg_left _ (pos j)
    have bound := outside j hit
    rcases (le_abs.mp bound) with h|h
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h t0)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · apply le_trans _ (le_add_of_nonneg_left (Real.exp_pos _).le)
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left h t0]
  have charge : (∑j∈s,mass Q p j)*Real.exp (t*u)≤∑j∈Finset.range (Q+1),W j := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum paid).trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ =>
      mul_nonneg (pos j) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)))
  have one (x:ℝ) : (centered p x)^Q≤Real.exp (Q*(x^2/8)) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ _ (bernoulli_centered h0 h1 x)
    unfold centered
    positivity
  have comb : (∑j∈Finset.range (Q+1),W j)≤2*Real.exp (Q*(t^2/8)) := by
    simp only [W,mul_add,Finset.sum_add_distrib,sum_mgf]
    simpa only [neg_sq,two_mul] using add_le_add (one t) (one (-t))
  have outcome := charge.trans comb
  exact ((le_div_iff₀ (Real.exp_pos (t*u))).mpr outcome).trans_eq (by
    rw [mul_div_assoc,←Real.exp_sub]
    congr 2
    dsimp [t]
    field_simp
    ring)

variable (Q r lo k:ℕ)

def minusCount (r:ℕ) := r*(r-1)/2
noncomputable def minusFraction (r:ℕ) : ℝ := (minusCount r:ℝ)/(r*r:ℕ)

theorem count_le_sites (r:ℕ) : minusCount r≤r*r := by
  have h := Finset.card_le_univ (minusPairs r)
  simpa [Fintype.card_prod,minusPairs_card,minusCount] using h

theorem physical_concentration (q:0<Q) (rp:0<r) (u:ℝ) (u0:0≤u)
    (miss:∀j≤Q,¬(lo≤j ∧ j≤lo+k)→u≤|(j:ℝ)-Q*minusFraction r|) :
    (binomialTail Q r lo k:ℝ)≤(r*r:ℕ)^Q*(2*Real.exp (-2*u^2/Q)) := by
  let N := r*r
  let a := minusCount r
  let p := minusFraction r
  have np : (0:ℝ)<N := by dsimp [N]; positivity
  have aN : a≤N := count_le_sites _
  have p0 : 0≤p := by dsimp [p,minusFraction]; positivity
  have p1 : p≤1 := by
    change (a:ℝ)/(N:ℝ)≤1
    exact (div_le_one np).mpr (by exact_mod_cast aN)
  let s := (Finset.range (Q+1)).filter (fun j => ¬(lo≤j ∧ j≤lo+k))
  have core := binomial_concentration Q q p u p0 p1 u0 s (Finset.filter_subset ..) (fun j h =>
    miss j (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)) (Finset.mem_filter.mp h).2)
  have denom : 1-p=((N-a:ℕ):ℝ)/N := by
    rw [Nat.cast_sub aN]
    change 1-(a:ℝ)/N=_
    field_simp
  apply le_trans _ (mul_le_mul_of_nonneg_left core (by positivity : 0≤(N:ℝ)^Q))
  rw [Finset.mul_sum]
  unfold binomialTail
  push_cast
  apply le_of_eq (Finset.sum_congr rfl ?_)
  intro j hj
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have eq : (N:ℝ)^j*(N:ℝ)^(Q-j)=(N:ℝ)^Q := by rw [←pow_add,Nat.add_sub_of_le le]
  change (Q.choose j:ℝ)*(a:ℝ)^j*((N-a:ℕ):ℝ)^(Q-j)=(N:ℝ)^Q*mass Q p j
  rw [mass,denom]
  change _=(N:ℝ)^Q*(_*((a:ℝ)/(N:ℝ))^j*_)
  rw [←eq,div_pow,div_pow]
  field_simp

end Paper7.MainLayout

#print axioms Paper7.MainLayout.bernoulli_centered
#print axioms Paper7.MainLayout.binomial_concentration
#print axioms Paper7.MainLayout.physical_concentration
