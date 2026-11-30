import Paper7.MainSparseParameter
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite and asymptotic balancing of the source sparsifier with the
leaf factor nu^2 / sqrt(lambda). The selected price is the largest
admissible dyadic exponent, with no hidden-constant optimization premise. -/

namespace Paper7.MainSparse
open scoped Topology
open Filter Asymptotics

def tradeoff (k ν t:ℕ) := ((2^t)^k*ν^(k+1))^2
def optimum (k ν L:ℕ) := Nat.findGreatest (fun t => tradeoff k ν t≤L) L
def varConstant (k:ℕ) := 5*(2^(safetyExponent k+2))^(k-1)
def leafOccurrence (k t:ℕ) := 4*(parameter k t)^(k-1)

theorem dyadic_bracket (k ν L:ℕ) (kp:0<k) (v:0<ν) (start:tradeoff k ν 0≤L) :
    tradeoff k ν (optimum k ν L)≤L ∧ L<tradeoff k ν (optimum k ν L+1) ∧
    optimum k ν L≤Nat.clog 2 L := by
  let t := optimum k ν L
  have cap : tradeoff k ν t≤L := Nat.findGreatest_spec (P := fun u => tradeoff k ν u≤L) (n := L) (m := 0) (Nat.zero_le _) start
  have base (u:ℕ) : 2^u≤tradeoff k ν u := by
    have a : 2^u≤(2^u)^k := by simpa using (Nat.pow_le_pow_right (by positivity : 0<2^u) kp)
    have b : 0<ν^(k+1) := pow_pos v _
    have c := Nat.le_mul_of_pos_right ((2^u)^k) b
    have d : (2^u)^k*ν^(k+1)≤((2^u)^k*ν^(k+1))^2 := by
      simpa using (Nat.pow_le_pow_right (show 0<(2^u)^k*ν^(k+1) by positivity) (show 1≤2 by decide))
    exact a.trans (c.trans d)
  have power := (base t).trans cap
  have below : t<L := t.lt_two_pow_self.trans_le power
  have bad := Nat.findGreatest_is_greatest (P := fun u => tradeoff k ν u≤L)
    (show optimum k ν L<optimum k ν L+1 by omega) (show t+1≤L by omega)
  exact ⟨cap,lt_of_not_ge bad,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (power.trans (Nat.le_pow_clog (by decide) L))⟩

theorem leaf_price (k ν L:ℕ) (kp:0<k) (v:0<ν) (start:tradeoff k ν 0≤L) (vn:Nat.clog 2 L≤ν) :
    (2^(optimum k ν L)*(leafOccurrence k (optimum k ν L)+1)*ν^2)^2≤(varConstant k)^2*L := by
  let t := optimum k ν L
  let A := 2^(safetyExponent k+2)
  let M := parameter k t
  have spec := dyadic_bracket k ν L kp v start
  have tν : t≤ν := spec.2.2.trans vn
  have ms : M≤A*2^t*ν := by
    apply (parameter_scale k t).trans
    have two : t+1≤2*ν := by omega
    apply (Nat.mul_le_mul_left (2^(safetyExponent k+1)*2^t) two).trans_eq
    dsimp [A]
    rw [show safetyExponent k+2=(safetyExponent k+1)+1 by omega,pow_succ]
    ring
  have mpos : 0<M := (by decide : 0<2).trans_le (parameter_test k t).1
  have b : leafOccurrence k t+1≤5*(A*2^t*ν)^(k-1) := by
    have one := Nat.one_le_pow (k-1) M mpos
    calc
      _ ≤ 5*M^(k-1) := by change 4*M^(k-1)+1≤_; omega
      _ ≤ _ := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left ms _)
  have kstep : k-1+1=k := by omega
  have νstep : k-1+2=k+1 := by omega
  have g : 2^t*(leafOccurrence k t+1)*ν^2 ≤ varConstant k*((2^t)^k*ν^(k+1)) := by
    apply (Nat.mul_le_mul_right (ν^2) (Nat.mul_le_mul_left (2^t) b)).trans_eq
    change _=5*A^(k-1)*((2^t)^k*ν^(k+1))
    simp only [mul_pow]
    have xx : (2^t)^k=(2^t)^(k-1)*(2^t) := by rw [←pow_succ,kstep]
    have vv : ν^(k+1)=ν^(k-1)*ν^2 := by rw [←pow_add,νstep]
    rw [xx,vv]
    ring
  apply (Nat.pow_le_pow_left g 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ spec.1

noncomputable def rate (k ν L:ℕ) : ℝ := (ν:ℝ)^(((k:ℝ)+1)/k)/(L:ℝ)^((2*(k:ℝ))⁻¹)

theorem price_rate (k ν L:ℕ) (kp:0<k) (v:0<ν) (start:tradeoff k ν 0≤L) :
    (1:ℝ)/2^(optimum k ν L)≤2*rate k ν L := by
  let t := optimum k ν L
  have bound := (dyadic_bracket k ν L kp v start).2.1.le
  have key : (L:ℝ)≤(((2:ℝ)^(t+1))^k*(ν:ℝ)^(k+1))^2 := by exact_mod_cast bound
  have kn : (k:ℝ)≠0 := by exact_mod_cast kp.ne'
  let y := ((2:ℝ)^(t+1))*(ν:ℝ)^(((k:ℝ)+1)/k)
  have shape : y^(2*k)=(((2:ℝ)^(t+1))^k*(ν:ℝ)^(k+1))^2 := by
    rw [Nat.mul_comm 2 k,pow_mul]
    congr 1
    dsimp [y]
    rw [mul_pow,←Real.rpow_mul_natCast (by positivity : 0≤(ν:ℝ)),div_mul_cancel₀ _ kn]
    norm_cast
  have low := Real.rpow_le_rpow (by positivity : 0≤(L:ℝ)) (key.trans_eq shape.symm)
    (by positivity : (0:ℝ)≤((2*k:ℕ):ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by dsimp [y]; positivity) (by omega : 2*k≠0)] at low
  have Lpos : 0<L := (show 0<tradeoff k ν 0 by unfold tradeoff; positivity).trans_le start
  have den : 0<(L:ℝ)^((2*(k:ℝ))⁻¹) := Real.rpow_pos_of_pos (by exact_mod_cast Lpos) _
  dsimp [rate]
  rw [mul_div_assoc',div_le_div_iff₀ (by positivity) den,one_mul]
  push_cast at low
  dsimp [y] at low
  rw [pow_succ] at low
  linarith only [low]

theorem clog_atTop : Tendsto (Nat.clog 2) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  simpa [Nat.clog_pow 2 a (by decide)] using Nat.clog_mono_right 2 hn

theorem clog_power_eventually (C d:ℕ) : ∀ᶠ n:ℕ in atTop,C*(Nat.clog 2 n)^d≤n := by
  let eps := (2*((C:ℝ)+1))⁻¹
  have pos : 0<eps := by dsimp [eps]; positivity
  have ev := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (r := 2) (by norm_num)).bound pos
  filter_upwards [clog_atTop.eventually ev,eventually_ge_atTop 2] with n bound large
  let ν := Nat.clog 2 n
  change ‖(ν:ℝ)^d‖≤eps*‖(2:ℝ)^ν‖ at bound
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at bound
  have scaled : 2*((C:ℝ)+1)*(ν:ℝ)^d≤(2:ℝ)^ν := by
    rw [mul_comm,←le_div_iff₀ (by positivity)]
    simpa [eps,div_eq_mul_inv,mul_comm] using bound
  have integer : 2*(C+1)*ν^d≤2^ν := by exact_mod_cast scaled
  have posν : 0<ν := Nat.clog_pos (by decide) large
  have below := Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega : 1<n)
  change 2^(ν-1)<n at below
  have eq : ν-1+1=ν := by omega
  have limit : 2^ν≤2*n := by
    calc
      _ = 2*2^(ν-1) := by rw [←pow_succ',eq]
      _ ≤ _ := Nat.mul_le_mul_left 2 below.le
  have rel := integer.trans limit
  change C*ν^d≤_
  nlinarith

theorem finite_rate (k ν L:ℕ) (kp:0<k) (v:0<ν) (start:tradeoff k ν 0≤L) (vn:Nat.clog 2 L≤ν) :
    (1:ℝ)/2^(optimum k ν L)+(leafOccurrence k (optimum k ν L)+1:ℝ)*(ν:ℝ)^2/Real.sqrt L≤
      2*(1+varConstant k)*rate k ν L := by
  let t := optimum k ν L
  let B := leafOccurrence k t
  let H := varConstant k
  have Lpos : 0<L := (show 0<tradeoff k ν 0 by unfold tradeoff; positivity).trans_le start
  have l : 0<(L:ℝ) := by exact_mod_cast Lpos
  have root := Real.sq_sqrt l.le
  have bound : ((2:ℝ)^t*(B+1)*(ν:ℝ)^2)^2≤(H:ℝ)^2*(L:ℝ) := by exact_mod_cast leaf_price k ν L kp v start vn
  have sq : ((2:ℝ)^t*(B+1)*(ν:ℝ)^2)^2≤((H:ℝ)*Real.sqrt L)^2 := by rwa [mul_pow (H:ℝ) (Real.sqrt L),root]
  have linear := le_of_sq_le_sq sq (by positivity)
  have pay : (B+1:ℝ)*(ν:ℝ)^2/Real.sqrt L≤(H:ℝ)*((1:ℝ)/2^t) := by
    rw [mul_one_div,div_le_div_iff₀ (Real.sqrt_pos.mpr l) (by positivity)]
    nlinarith only [linear]
  have small := price_rate k ν L kp v start
  change (1:ℝ)/2^t+(B+1:ℝ)*(ν:ℝ)^2/Real.sqrt L≤2*(1+H)*rate k ν L
  calc
    _ ≤ (1+(H:ℝ))*(1/2^t) := by linarith only [pay]
    _ ≤ (1+(H:ℝ))*(2*rate k ν L) := mul_le_mul_of_nonneg_left small (by positivity)
    _ = _ := by ring

theorem eventually_rate (k:ℕ) (kp:0<k) : ∀ᶠ L:ℕ in atTop,
    (1:ℝ)/2^(optimum k (Nat.clog 2 L) L)+
      (leafOccurrence k (optimum k (Nat.clog 2 L) L)+1:ℝ)*(Nat.clog 2 L:ℝ)^2/Real.sqrt L≤
      2*(1+varConstant k)*rate k (Nat.clog 2 L) L := by
  filter_upwards [clog_power_eventually 1 ((k+1)*2),eventually_ge_atTop 2] with L bound large
  apply finite_rate k _ _ kp (Nat.clog_pos (by decide) large) _ le_rfl
  simpa [tradeoff,pow_mul] using bound

end Paper7.MainSparse

#print axioms Paper7.MainSparse.dyadic_bracket
#print axioms Paper7.MainSparse.leaf_price
#print axioms Paper7.MainSparse.price_rate

#print axioms Paper7.MainSparse.eventually_rate
