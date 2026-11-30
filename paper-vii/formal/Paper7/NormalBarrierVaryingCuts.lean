import Paper7.NormalBarrierGuardedLists
import Mathlib.Analysis.SpecialFunctions.Exp

/-! One accepting-input probability law for every later finite family
of changing balanced layouts, with per-context thresholds. The law
is fixed before the candidates or a full-input selector are chosen. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
open DNNF Crossing

theorem exponential_ratio (n e k:ℕ) (p κ Δ:ℝ) (hp:0≤p) (small:p≤1/4)
    (edge:2*(e:ℝ)≤Δ*n) (matching:κ*n≤k) (rate:Δ*p≤κ/4) :
    Real.sqrt ((1-p)^k)/(1-p^2)^e≤Real.exp (-κ*p*n/4) := by
  have pn : p≤1 := by linarith
  have one : 0<1-p^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr small) (by linarith : 0≤1/4+p)]
  have first : 1-p≤Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have square : (Real.exp (-p))^k=Real.exp (-p*k/2)^2 := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]; congr 1; push_cast; ring
  have root := Real.sqrt_le_sqrt (pow_le_pow_left₀ (sub_nonneg.mpr pn) first k)
  rw [square,Real.sqrt_sq (Real.exp_pos _).le] at root
  have psq : p^2≤1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr small) (by linarith : 0≤1/4+p)]
  have second : (1-p^2)⁻¹≤Real.exp (2*p^2) := by
    apply (inv_le_iff_one_le_mul₀ one).mpr
    have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*p^2)) one.le
    nlinarith only [t,mul_nonneg (sq_nonneg p) (by linarith : 0≤1-2*p^2)]
  have ex := pow_le_pow_left₀ (inv_nonneg.mpr one.le) second e
  have exponent : -p*k/2+(e:ℝ)*(2*p^2)≤ -κ*p*n/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left matching hp,mul_le_mul_of_nonneg_left edge (sq_nonneg p),
      mul_le_mul_of_nonneg_right rate (mul_nonneg hp (Nat.cast_nonneg n))]
  calc
    _ = Real.sqrt ((1-p)^k)*((1-p^2)⁻¹)^e := by rw [inv_pow,div_eq_mul_inv]
    _ ≤ Real.exp (-p*k/2)*(Real.exp (2*p^2))^e :=
      mul_le_mul root ex (pow_nonneg (inv_nonneg.mpr one.le) _) (Real.exp_pos _).le
    _ = Real.exp (-p*k/2+(e:ℝ)*(2*p^2)) := by rw [←Real.exp_nat_mul,Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr exponent

def density : ℝ := 1/99840
def chance : ℝ := density/(4*64)
def price : ℝ := density*chance/4

theorem price_pos : 0<price := by norm_num [price,chance,density]

theorem one_layout {m:ℕ} {G:Graph (Fin (4*m))} (degree:∀v,(G.adj v).card≤64)
    (expands:∀S,Balanced (4*m) S→∃M:Matching G S,4*m≤99840*M.edges.card)
    (C:Context G) (bal:Balanced (4*m) C.side) (t:ℝ) (ht:0≤t) :
    mass (positiveWeight G chance) (C.low t)≤t*Real.exp (-price*(4*m)) := by
  obtain ⟨M,extract⟩ := expands C.side bal
  have hg := edge_halves G 64 degree
  simp only [Fintype.card_fin] at hg
  have ma : density*((4*m:ℕ):ℝ)≤M.edges.card := by
    have h : ((4*m:ℕ):ℝ)≤99840*M.edges.card := by exact_mod_cast extract
    dsimp [density]; linarith
  rw [Nat.mul_comm (4*m) 64] at hg
  have ratio := exponential_ratio (4*m) (graphEdges G).card M.edges.card chance density 64
    (by norm_num [chance,density]) (by norm_num [chance,density])
    (by exact_mod_cast hg) ma
    (by norm_num [chance,density])
  have h := (cond_low C M (by norm_num [chance,density]) (by norm_num [chance,density]) ht).trans (mul_le_mul_of_nonneg_left ratio ht)
  convert h using 3; push_cast; unfold price; ring

theorem family_menu (m:ℕ) (hm:0<m) :
    ∃G:Graph (Fin (4*m)),(∀v,(G.adj v).card≤64) ∧
      (∑z,positiveWeight G chance z)=1 ∧ (∀z,0≤positiveWeight G chance z) ∧
      (∀z,0<positiveWeight G chance z→G.pos z) ∧
      ∀ {J:Type} [Fintype J] (C:J→Context G) (t:J→ℝ),
        (∀j,Balanced (4*m) (C j).side)→(∀j,0≤t j)→
        mass (positiveWeight G chance) (fun z => ∃j,(C j).low (t j) z)≤
          (∑j,t j)*Real.exp (-price*(4*m)) := by
  obtain ⟨G,deg,expands⟩ := family m hm
  have ch : 0≤chance := by norm_num [chance,density]
  have upper : chance≤1 := by norm_num [chance,density]
  have pos : 0<mass (mu chance) G.pos := lt_of_lt_of_le (pow_pos (by norm_num [chance,density]) _) (positive_mass G ch upper)
  refine ⟨G,deg,cond_total G chance pos,cond_nonneg G ch upper,?_,?_⟩
  · intro z h; by_contra no; simp [positiveWeight,ind,no] at h
  · intro J jf C t balanced low
    calc
      _ ≤ ∑j,mass (positiveWeight G chance) ((C j).low (t j)) :=
        mass_cover (cond_nonneg G ch upper) (fun _ h => h)
      _ ≤ ∑j,t j*Real.exp (-price*(4*m)) := Finset.sum_le_sum (fun j _ => one_layout deg expands (C j) (balanced _) _ (low _))
      _ = _ := (Finset.sum_mul ..).symm

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.family_menu
