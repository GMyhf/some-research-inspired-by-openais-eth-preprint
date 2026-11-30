import Paper7.OrdinaryMenuCellMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! The original 9/10 degree threshold and 1/1000 cell/packet scale
satisfy the finite energy and deletion inequalities for all large M.
All constants below are independent of the source signs and geometry. -/
namespace Paper7.OrdinaryMenuCells
open Filter
open scoped Topology

theorem absorb (A c:ℝ) (hc:c<1):∀ᶠ M:ℕ in atTop,A*(M:ℝ)^c≤(M:ℝ):=by
  have rate: Tendsto (fun n:ℕ=>(n:ℝ)^(1-c)) atTop atTop:=
    (tendsto_rpow_atTop (sub_pos.mpr hc)).comp tendsto_natCast_atTop_atTop
  filter_upwards [rate.eventually_ge_atTop A,eventually_ge_atTop (1:ℕ)] with M lim pos
  have hz:0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  calc A*(M:ℝ)^c≤(M:ℝ)^(1-c)*(M:ℝ)^c:=mul_le_mul_of_nonneg_right lim (Real.rpow_nonneg hz.le _)
       _=M:=by rw [←Real.rpow_add hz,sub_add_cancel,Real.rpow_one]

theorem margins (r:ℕ):∀ᶠ M:ℕ in atTop,∀L D h:ℕ,
    (L:ℝ)≤(M:ℝ)^(1/1000:ℝ)→(D:ℝ)≤(M:ℝ)^(1/1000:ℝ)→h*h≤M→
    32*⌈(M:ℝ)^(9/10:ℝ)⌉₊*D^2≤M ∧
    1024*(2*L*r)*r^2≤M ∧ 4*(r*r)*L*h≤M:=by
  filter_upwards [absorb 64 (9/10+2*(1/1000)) (by norm_num),
    absorb (2048*(r:ℝ)^3) (1/1000) (by norm_num),
    absorb (4*(r:ℝ)^2) (1/1000+1/2) (by norm_num),eventually_ge_atTop (1:ℕ)] with M cell menu sparse pos
  intro L D h LL DD hh
  have hz:1≤(M:ℝ):=by exact_mod_cast pos
  have p:0<(M:ℝ):=by linarith
  have v:1≤(M:ℝ)^(9/10:ℝ):=Real.one_le_rpow hz (by norm_num)
  have up:(⌈(M:ℝ)^(9/10:ℝ)⌉₊:ℝ)≤2*(M:ℝ)^(9/10:ℝ):=by
    have q:=Nat.ceil_lt_add_one (le_trans (by norm_num:0≤(1:ℝ)) v);linarith
  have H:(h:ℝ)≤(M:ℝ)^(1/2:ℝ):=by
    rw [←Real.sqrt_eq_rpow];exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by simpa only [pow_two] using (show (h:ℝ)*h≤M by exact_mod_cast hh))
  have mult:(D:ℝ)^2≤((M:ℝ)^(1/1000:ℝ))^2:=pow_le_pow_left₀ (by positivity) DD 2
  have eq_:((M:ℝ)^(1/1000:ℝ))^2=(M:ℝ)^(2*(1/1000):ℝ):=by
    rw [←Real.rpow_mul_natCast p.le];congr 1;norm_num
  rw [eq_] at mult
  have a:32*(⌈(M:ℝ)^(9/10:ℝ)⌉₊:ℝ)*(D:ℝ)^2≤M:=by
    calc _≤32*(2*(M:ℝ)^(9/10:ℝ))*((M:ℝ)^(2*(1/1000):ℝ)):=mul_le_mul (by linarith) mult (by positivity) (by positivity)
         _=64*(M:ℝ)^(9/10+2*(1/1000):ℝ):=by rw [Real.rpow_add p];ring
         _≤_:=cell
  have b:1024*(2*(L:ℝ)*r)*r^2≤M:=by
    calc _=(2048*(r:ℝ)^3)*L:=by ring
         _≤_:=mul_le_mul_of_nonneg_left LL (by positivity)
         _≤_:=menu
  have z:(L:ℝ)*h≤(M:ℝ)^(1/1000+1/2:ℝ):=by
    rw [Real.rpow_add p];exact mul_le_mul LL H (by positivity) (Real.rpow_nonneg p.le _)
  have c:4*((r:ℝ)*r)*L*h≤M:=by
    calc _=(4*(r:ℝ)^2)*((L:ℝ)*h):=by ring
         _≤_:=mul_le_mul_of_nonneg_left z (by positivity)
         _≤_:=sparse
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c⟩
end Paper7.OrdinaryMenuCells
#print axioms Paper7.OrdinaryMenuCells.margins
