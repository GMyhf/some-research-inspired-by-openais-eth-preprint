import Paper7.NormalBarrierBalancedWitnessMenus
import Mathlib.Analysis.SpecificLimits.Normed

/-! The polynomial schedule for all fan-in-two bijection circuits with
at most w^a gates. The same list works for every such circuit. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessMenus
open QuadraticVerifier WitnessSampling WitnessThickness Filter
open scoped BigOperators Classical Topology

def power (a : ℕ) := max 3 (a+1)
def factor (a : ℕ) := 32*(4*(a+3)+5)
def target (a w : ℕ) := factor a * w^power a

theorem bits_bound (w a : ℕ) (hw : 2≤w) : bits w (w^a) ≤ (a+3)*w := by
  let e := w*(a+1)
  have small : w≤2^w := (Nat.lt_two_pow_self).le
  have wle : w≤e := by dsimp [e]; nlinarith
  have ale : w*a≤e := by dsimp [e]; nlinarith
  have wcap : w≤2^e := small.trans (Nat.pow_le_pow_right (by decide) wle)
  have bcap : w^a≤2^e := (Nat.pow_le_pow_left small a).trans (by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) ale)
  have good : w+2+w^a ≤2^(e+2) := by rw [pow_add]; norm_num; omega
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  exact good.trans (Nat.pow_le_pow_right (by decide) (show e+2≤(a+3)*w by dsimp [e]; nlinarith))

theorem spacing (w a : ℕ) (hw : 2≤w) : 32*(exponent w (w^a)+1) ≤ target a w := by
  let h := w^power a
  have pos : 0<w := by omega
  have one : 1≤h := Nat.one_le_pow _ _ pos
  have hi (j : ℕ) (hj : j≤power a) : w^j≤h := Nat.pow_le_pow_right pos hj
  have hw1 : w≤h := by simpa using hi 1 (le_trans (by decide : 1≤3) (le_max_left ..))
  have hw2 : w*w≤h := by simpa only [pow_two] using hi 2 (le_trans (by decide : 2≤3) (le_max_left ..))
  have ha : w^a≤h := hi a ((Nat.le_succ _).trans (le_max_right ..))
  have hmul : w*w^a≤h := by simpa only [pow_succ'] using hi (a+1) (le_max_right ..)
  have cap := bits_bound w a hw
  have low : bits w (w^a) ≤ (a+3)*h := cap.trans (Nat.mul_le_mul_left _ hw1)
  have bmul : bits w (w^a)*w^a ≤ (a+3)*h :=
    (Nat.mul_le_mul_right _ cap).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hmul)
  have wmul : bits w (w^a)*w ≤ (a+3)*h :=
    (Nat.mul_le_mul_right _ cap).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hw2)
  change 32*(bits w (w^a)+(4+2*bits w (w^a))*w^a+bits w (w^a)*w+1) ≤ (32*(4*(a+3)+5))*h
  nlinarith only [low,bmul,wmul,ha,one]

theorem eventually_fits (a : ℕ) : ∀ᶠ w : ℕ in atTop, 2*target a w < 2^w := by
  have pos : (0:ℝ)<2*(factor a:ℝ) := by unfold factor; positivity
  have bound := (tendsto_pow_const_div_const_pow_of_one_lt (power a) (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (show (0:ℝ)<1/(2*(factor a:ℝ)) by positivity))
  filter_upwards [bound] with w hw
  change (w:ℝ)^power a / (2:ℝ)^w < 1/(2*(factor a:ℝ)) at hw
  rw [div_lt_div_iff₀ (by positivity) pos,one_mul] at hw
  change 2*(factor a*w^power a) < 2^w
  have out : (2:ℝ)*((factor a:ℝ)*(w:ℝ)^power a) < 2^w := by linarith only [hw]
  exact_mod_cast out

theorem exp_room (k l : ℕ) (gap : 32*(k+1) ≤ 2^l) :
    (2:ℝ)^k*Real.exp (-(2:ℝ)^l/32)<1/2 := by
  have two : (2:ℝ)<Real.exp 1 := by linarith only [Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)]
  have power : (2:ℝ)^k≤Real.exp (k:ℝ) := by
    have eq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) two.le k
    simpa only [←Real.exp_nat_mul,mul_one] using eq
  have g : (32:ℝ)*(k+1)≤2^l := by exact_mod_cast gap
  calc
    _ ≤ Real.exp (k:ℝ)*Real.exp (-(2:ℝ)^l/32) := mul_le_mul_of_nonneg_right power (Real.exp_pos _).le
    _ = Real.exp ((k:ℝ)-2^l/32) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ < _ := by rw [Real.exp_neg,←one_div,div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0:ℝ)<2)]; simpa using two

theorem bounded_permutations (a : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∃ l<w, w^power a≤2^l ∧ 2^l≤2*(factor a*w^power a) ∧
      ∃ W : Finset (Finset (Fin w)), W.Nonempty ∧ W.card≤2^l ∧
        (circuit W).length≤2^l*(4*w+4)+1 ∧
        ∀ (t : Menu w (w^a)) (d : ℕ) (c : WitnessPins.Coeff (Fin w ⊕ Fin d)),
          (∀ z, (∃ y : Finset (Fin d), anf c (z.disjSum y)≠0) ↔ (perm t).symm z∈W) →
          2^((w-l+1)/2)≤(supportOf c).card ∧ ∃ M∈supportOf c, w-l≤M.toLeft.card := by
  filter_upwards [eventually_fits a,eventually_ge_atTop 2] with w fits hw
  let l := Nat.clog 2 (target a w)
  have floor : target a w≤2^l := Nat.le_pow_clog (by decide) _
  have positive : 1<target a w := by
    have q : 0<w^power a := Nat.pow_pos (by omega)
    unfold target factor
    nlinarith only [q,Nat.mul_le_mul_right (w^power a) (show 1≤4*(a+3)+5 by omega)]
  have e : w=w-1+1 := by omega
  have halve : target a w ≤2^(w-1) := by
    conv_rhs at fits => enter [2]; rw [e]
    rw [pow_succ'] at fits
    omega
  have small : l<w := by
    have h := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr halve
    change Nat.clog 2 (target a w)<w
    omega
  have lpos : 0<l := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using positive)
  have upper : 2^l ≤ 2*target a w := by
    conv_lhs => enter [2]; rw [show l=l-1+1 from by omega]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by decide) positive).le
  have low : w^power a≤target a w := by
    exact Nat.le_mul_of_pos_left _ (by unfold factor; positivity)
  let A := (Finset.Iio (⟨l,small⟩ : Fin w))ᶜ
  have ac : Aᶜ.card = l := by simp [A,Fin.card_Iio]
  have card : A.card = w-l := by simp [A,Fin.card_Iio,Finset.card_compl]
  obtain ⟨W,ne,size,cost,thick⟩ := menu_lists w (w^a) A (by
    rw [ac]
    exact exp_room _ _ ((spacing w a hw).trans floor))
  rw [ac] at size cost
  rw [card] at thick
  exact ⟨l,small,low.trans floor,upper,W,ne,size,cost,thick⟩

end Paper7.NormalBarrier.WitnessMenus

#print axioms Paper7.NormalBarrier.WitnessMenus.bounded_permutations
