import Paper7.MainSparseWhole
import Paper7.CapacityPatternsEntropy

/-! Subexponential bound for the actual two-pass local vector visits.
The count ranges over all corrections, all measurement words, all groups,
and all positive Hermite nodes of a fully constructed original CNF leaf. -/

namespace Paper7.MainVisits
open scoped BigOperators
open CapacityPatternsFinite

theorem correction_volume (n q:ℕ) :
    corrections n q≤2^q*volume n (min n q) := by
  unfold corrections volume
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have le := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (min_le_right n q)
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)

theorem twoPow_exp (n:ℕ) : (2:ℝ)^n≤Real.exp n := by
  rw [show (n:ℝ)=n*(1:ℝ) by simp,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _

theorem correction_price (n q ν:ℕ) :
    (corrections n q:ℝ)≤Real.exp ((q:ℝ)*(ν+1)+n/(2:ℝ)^ν) := by
  let X := (2:ℝ)^ν
  have xp : 0<X := by dsimp [X]; positivity
  have one : 1≤X := one_le_pow₀ (show (1:ℝ)≤2 by norm_num)
  let j := min n q
  have bound := CapacityPatternsEntropy.volume_tilted_le n j (min_le_left ..) X⁻¹
    (inv_nonneg.mpr xp.le) (inv_le_one_of_one_le₀ one)
  have grow : (1+X⁻¹)^n≤Real.exp (n/X) := by
    rw [div_eq_mul_inv,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp X⁻¹) _
  have tilt := bound.trans grow
  rw [inv_pow,←div_eq_mul_inv] at tilt
  have vol := (div_le_iff₀ (pow_pos xp j)).mp tilt
  have rise : X^j≤X^q := pow_le_pow_right₀ one (min_le_right ..)
  have cap : (corrections n q:ℝ)≤(2:ℝ)^q*(volume n j:ℝ) := by exact_mod_cast correction_volume n q
  calc
    _ ≤ (2:ℝ)^q*(Real.exp (n/X)*X^q) := cap.trans (mul_le_mul_of_nonneg_left
      (vol.trans (mul_le_mul_of_nonneg_left rise (Real.exp_pos _).le)) (by positivity))
    _ = (2:ℝ)^(q*(ν+1))*Real.exp (n/X) := by dsimp [X]; rw [Nat.mul_add,mul_one,pow_add,mul_comm q ν,pow_mul]; ring
    _ ≤ Real.exp (q*(ν+1):ℕ)*Real.exp (n/X) := mul_le_mul_of_nonneg_right (twoPow_exp _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; push_cast; rfl

end Paper7.MainVisits

namespace Paper7.MainSparse
open scoped BigOperators Polynomial Topology
open Filter MainLayout MainGroups MainVisits

variable {V:Type} [Fintype V] [DecidableEq V]

noncomputable def work (N:ℕ) :=
  let s := schedule N
  2*s.Q*s.r*corrections N s.q*(2*((s.r*s.r)^s.Q)+1)^(2*N/(s.r*s.L))*2^(2*N/s.r)

noncomputable def SourcePlan.visits {R:Type} [CommRing R] [Algebra ℚ R] {G:Form V} (A:SourcePlan G)
    (w:V→Bool→R) := let s := schedule (physical G)
  ∑t:Fin s.Q,nodeVisits (A.P.layout s.lo (s.R-1) t) s.q (A.P.physicalRow (alternator s.lo (s.R-1)) (point s.Q))
    (point s.Q t) (MainCNF.factors (prepared G)) (MainCNF.cloneWeight (three G) (gateWeights G w))

theorem SourcePlan.visit_bound {R:Type} [CommRing R] [Algebra ℚ R] {G:Form V} (A:SourcePlan G)
    (w:V→Bool→R) (rpos:0<(schedule (physical G)).r) (lpos:0<(schedule (physical G)).L) :
    A.visits w≤work (physical G) := by
  let N := physical G
  let s := schedule N
  have cost := total_visits (fun t:Fin s.Q => A.P.layout s.lo (s.R-1) t) (point s.Q)
    s.q s.r (2*N/(s.r*s.L)) ((s.r*s.r)^s.Q) (2*N/s.r) (fun _ => le_rfl)
    (fun t => (Nat.le_div_iff_mul_le (Nat.mul_pos rpos lpos)).mpr (A.measure_count t))
    (fun t => by simpa only [Fintype.card_fin] using (A.P.layout_norm s.lo (s.R-1) t).le) (fun t g => (Nat.le_div_iff_mul_le rpos).mpr (by
      change A.P.size t g*s.r≤2*N
      rw [Nat.mul_comm]
      exact A.group_width t g))
    (A.P.physicalRow (alternator s.lo (s.R-1)) (point s.Q)) (MainCNF.factors (prepared G))
    (MainCNF.cloneWeight (three G) (gateWeights G w))
  simpa only [Fintype.card_fin] using cost

theorem work_eventually : ∀ᶠ N:ℕ in atTop,
    (work N:ℝ)≤2*(N:ℝ)^2*Real.exp (20000*N*(Nat.clog 2 (Nat.clog 2 N):ℝ)^2/Real.sqrt (Nat.clog 2 N)) := by
  filter_upwards [clog_atTop.eventually (size_tests 1),clog_atTop.eventually (eventually_ge_atTop 3),
    clog_power_eventually 1 1,eventually_ge_atTop 2] with N data size LN Npos
  let s := schedule N
  let L := s.L
  let ν := s.ν
  let Q := s.Q
  let r := s.r
  let R := s.R
  let q := s.q
  let D := (r*r)^Q
  let C := 2*N/(r*L)
  let w := 2*N/r
  change 0<ν ∧ 2≤r ∧ 32≤R ∧ 6*R≤Q ∧ 128*ν*Q≤L ∧ L≤256*ν*Q ∧ r^2≤L ∧
    (1+3)^2*L≤R^2 ∧ D≤2^(L/128) at data
  change 3≤L at size
  have LNn : L≤N := by simpa [L,s,schedule] using LN
  obtain ⟨v,r2,r32,_,_,qlo,rsm,_,Dcap⟩ := data
  have lpos : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have root := Real.sq_sqrt lpos.le
  have hroot := Real.sqrt_pos.mpr lpos
  have rpos : (0:ℝ)<r := by exact_mod_cast (by omega : 0<r)
  have vv : (1:ℝ)≤ν := by exact_mod_cast v
  have V2 : 1≤(ν:ℝ)^2 := by nlinarith
  have N0 : 0≤(N:ℝ) := Nat.cast_nonneg _
  have localR : (R:ℝ)≤8*Real.sqrt L := by
    have sr : (L.sqrt:ℝ)≤Real.sqrt L := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.sqrt_le' L
    have ceil := (sqrtCeil_bounds L).2.1
    have ci : (sqrtCeil L:ℝ)≤L.sqrt+1 := by exact_mod_cast ceil
    have one : 1≤Real.sqrt L := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (by omega : 1≤L))
    change ((4*sqrtCeil L:ℕ):ℝ)≤_
    push_cast
    linarith
  have qpay : (q:ℝ)*Real.sqrt L≤6144*N*ν := by
    have load : q*Q≤3*N*(R-1) := Nat.div_mul_le_self ..
    have rr : (R-1:ℕ)≤R := Nat.sub_le .. 
    have gr : (q:ℝ)*Q≤3*N*(R:ℝ) := by exact_mod_cast load.trans (Nat.mul_le_mul_left _ rr)
    have grown := gr.trans (mul_le_mul_of_nonneg_left localR (by positivity))
    have low : (L:ℝ)≤256*ν*(Q:ℝ) := by exact_mod_cast qlo
    apply (mul_le_mul_iff_left₀ hroot).mp
    calc
      _ = q*(L:ℝ) := by nlinarith only [root]
      _ ≤ q*(256*ν*Q:ℝ) := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
      _ = (256*ν)*(q*Q:ℝ) := by ring
      _ ≤ (256*ν)*(3*N*(8*Real.sqrt L)) := mul_le_mul_of_nonneg_left grown (by positivity)
      _ = _ := by ring
  have invr : Real.sqrt L≤2*r*(ν:ℝ)^2 := by
    have bound := (group_max L ν v).2.le
    have next : r+1≤2*r := by omega
    have cap := bound.trans (Nat.mul_le_mul_right (ν^4) (Nat.pow_le_pow_left next 2))
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    exact_mod_cast (cap.trans_eq (by ring : (2*r)^2*ν^4=(2*r*ν^2)^2))
  let unit := (N:ℝ)*(ν:ℝ)^2
  have debt : (q:ℝ)*(ν+1)*Real.sqrt L≤12288*unit := by
    have h := mul_le_mul_of_nonneg_right qpay (by positivity : 0≤(ν:ℝ)+1)
    have vcap := mul_le_mul_of_nonneg_left (show (ν:ℝ)+1≤2*ν by linarith) (by positivity : 0≤6144*(N:ℝ)*ν)
    dsimp [unit]; nlinarith only [h,vcap]
  have gas : (N:ℝ)/(2:ℝ)^ν*Real.sqrt L≤unit := by
    have le : (L:ℝ)≤(2:ℝ)^ν := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) L
    have srL : Real.sqrt L≤L := by nlinarith [show (1:ℝ)≤L by exact_mod_cast (by omega : 1≤L)]
    have cheap : Real.sqrt L/(2:ℝ)^ν≤1 := (div_le_one (by positivity)).mpr (srL.trans le)
    have sm := mul_le_mul_of_nonneg_left (cheap.trans V2) N0
    dsimp [unit]
    convert sm using 1; ring
  have tally : (C:ℝ)*(L+2)*Real.sqrt L≤12*unit := by
    have bound : C*(r*L)≤2*N := Nat.div_mul_le_self ..
    have cast : (C:ℝ)*(r*L)≤2*N := by exact_mod_cast bound
    have l3 : (L:ℝ)+2≤3*L := by exact_mod_cast (by omega : L+2≤3*L)
    have oneQ := mul_le_mul_of_nonneg_left invr (by positivity : 0≤(C:ℝ)*(L+2))
    have twoQ := mul_le_mul_of_nonneg_left cast (by positivity : 0≤6*(ν:ℝ)^2)
    have threeQ := mul_le_mul_of_nonneg_left l3 (by positivity : 0≤(C:ℝ)*(2*r*ν^2))
    dsimp [unit]
    nlinarith only [oneQ,twoQ,threeQ]
  have span : (w:ℝ)*Real.sqrt L≤4*unit := by
    have bound : w*r≤2*N := Nat.div_mul_le_self ..
    have cast : (w:ℝ)*r≤2*N := by exact_mod_cast bound
    have first := mul_le_mul_of_nonneg_left invr (Nat.cast_nonneg w)
    have second := mul_le_mul_of_nonneg_right cast (by positivity : 0≤2*(ν:ℝ)^2)
    dsimp [unit]; nlinarith only [first,second]
  have all : (q:ℝ)*(ν+1)+N/(2:ℝ)^ν+C*(L+2)+w≤20000*N*(ν:ℝ)^2/Real.sqrt L := by
    apply (le_div_iff₀ hroot).mpr
    have cash : 0≤unit := by dsimp [unit]; positivity
    change _≤20000*(N:ℝ)*(ν:ℝ)^2
    dsimp [unit] at *
    nlinarith only [debt,gas,tally,span,cash]
  have Dc : 2*D+1≤2^(L+2) := by
    have cap := Dcap.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self L 128))
    have one := Nat.one_le_pow L 2 (by decide)
    rw [pow_add]; omega
  have meas : ((2*D+1:ℕ):ℝ)^C≤Real.exp (C*(L+2):ℕ) := by
    apply le_trans _ (twoPow_exp _)
    exact_mod_cast (Nat.pow_le_pow_left Dc C).trans_eq (by rw [←pow_mul,Nat.mul_comm])
  have qn : Q≤N := (Nat.div_le_self ..).trans LNn
  have rn : r≤N := ((Nat.le_self_pow (by decide : 2≠0) r).trans rsm).trans LNn
  have pref : ((2*Q*r:ℕ):ℝ)≤2*(N:ℝ)^2 := by exact_mod_cast (show 2*Q*r≤2*N^2 by nlinarith [Nat.mul_le_mul qn rn])
  change ((2*Q*r*corrections N q*(2*D+1)^C*2^w:ℕ):ℝ)≤2*(N:ℝ)^2*Real.exp (20000*N*(ν:ℝ)^2/Real.sqrt L)
  push_cast
  have first := mul_le_mul pref (correction_price N q ν) (by positivity) (by positivity)
  have sec := mul_le_mul first meas (by positivity) (by positivity)
  have third := mul_le_mul sec (twoPow_exp w) (by positivity) (by positivity)
  push_cast at third
  apply third.trans
  rw [mul_assoc (2*(N:ℝ)^2),mul_assoc (2*(N:ℝ)^2),←Real.exp_add,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith only [all])

end Paper7.MainSparse

#print axioms Paper7.MainVisits.correction_price
#print axioms Paper7.MainSparse.SourcePlan.visit_bound
#print axioms Paper7.MainSparse.work_eventually
