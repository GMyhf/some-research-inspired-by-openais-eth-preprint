import Paper7.MainLayoutWindow
import Paper7.MainSparseOptimization
import Mathlib.Data.Nat.Sqrt

/-! The original MAIN parameter schedule. All integer feasibility
tests for the constructed scope design hold eventually for every
polylogarithmic incidence degree and factor width. -/

namespace Paper7.MainLayout
open Filter Asymptotics
open scoped Topology

def groups (L ν:ℕ) := Nat.sqrt (L/ν^4)
def timeNodes (L ν:ℕ) := L/(128*ν)
def sqrtCeil (L:ℕ) := if L.sqrt^2=L then L.sqrt else L.sqrt+1
def band (β L:ℕ) := (β+3)*sqrtCeil L

theorem sqrtCeil_bounds (L:ℕ) : L≤(sqrtCeil L)^2 ∧ sqrtCeil L≤L.sqrt+1 ∧ L.sqrt≤sqrtCeil L := by
  unfold sqrtCeil
  split
  next h => exact ⟨h.ge,by omega,le_rfl⟩
  next => exact ⟨(Nat.lt_succ_sqrt' L).le,le_rfl,by omega⟩

theorem group_max (L ν:ℕ) (v:0<ν) : groups L ν^2*ν^4≤L ∧ L<(groups L ν+1)^2*ν^4 := by
  have vp : 0<ν^4 := pow_pos v _
  exact ⟨(Nat.le_div_iff_mul_le vp).mp (Nat.sqrt_le' _),(Nat.div_lt_iff_lt_mul vp).mp (Nat.lt_succ_sqrt' _)⟩

theorem size_tests (β:ℕ) : ∀ᶠ L:ℕ in atTop,
    let ν := Nat.clog 2 L
    let r := groups L ν
    let Q := timeNodes L ν
    let R := band β L
    0<ν ∧ 2≤r ∧ 32≤R ∧ 6*R≤Q ∧ 128*ν*Q≤L ∧ L≤256*ν*Q ∧
    r^2≤L ∧ (β+3)^2*L≤R^2 ∧ (r*r)^Q≤2^(L/128) := by
  let C := 1536*(β+3)
  filter_upwards [MainSparse.clog_power_eventually 4 4,MainSparse.clog_power_eventually (C^2) 2,
    eventually_ge_atTop 1024] with L gr spr large
  let ν := Nat.clog 2 L
  let r := groups L ν
  let Q := timeNodes L ν
  let R := band β L
  have v : 0<ν := Nat.clog_pos (by decide) (by omega)
  have v4 : 0<ν^4 := pow_pos v _
  have r2 : 2≤r := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le v4).mpr gr)
  have sm : C*ν≤L.sqrt := Nat.le_sqrt'.mpr (by rw [mul_pow]; exact spr)
  have geRoot : 32≤L.sqrt := Nat.le_sqrt'.mpr large
  have csize := sqrtCeil_bounds L
  have R32 : 32≤R := (geRoot.trans csize.2.2).trans (Nat.le_mul_of_pos_left _ (by omega : 0<β+3))
  have vp : 0<128*ν := by positivity
  have enough : 6*R≤Q := by
    apply (Nat.le_div_iff_mul_le vp).mpr
    have ceil : sqrtCeil L≤2*L.sqrt := by omega
    calc
      _ ≤ 6*((β+3)*(2*L.sqrt))*(128*ν) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ ceil))
      _ = C*ν*L.sqrt := by dsimp [C]; ring
      _ ≤ L.sqrt*L.sqrt := Nat.mul_le_mul_right _ sm
      _ ≤ _ := Nat.sqrt_le L
  have qRange : 128*ν*Q≤L := Nat.mul_div_le ..
  have qOther : L<128*ν*(Q+1) := Nat.lt_mul_div_succ L vp
  have qPos : 1≤Q := by omega
  have nbig : L≤256*ν*Q := by
    apply qOther.le.trans
    nlinarith [Nat.mul_le_mul_left (128*ν) (show Q+1≤2*Q by omega)]
  have mass := (group_max L ν v).1
  have rSL : r^2≤L := (Nat.le_mul_of_pos_right (r^2) v4).trans mass
  have spread : (β+3)^2*L≤R^2 := by
    dsimp [R,band]
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ csize.1
  have rPower : r*r≤2^ν := (by simpa [pow_two] using rSL : r*r≤L).trans (Nat.le_pow_clog (by decide) _)
  have vQ : ν*Q≤L/128 := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith only [qRange])
  have D : (r*r)^Q≤2^(L/128) := by
    apply (Nat.pow_le_pow_left rPower _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) vQ
  exact ⟨v,r2,R32,enough,qRange,nbig,rSL,spread,D⟩

theorem power_vs_exp (C d:ℕ) : ∀ᶠ L:ℕ in atTop,C*L^d≤2^L := by
  let eps := ((C:ℝ)+1)⁻¹
  have pos : 0<eps := by dsimp [eps]; positivity
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (r := 2) (by norm_num)).bound pos] with L bound
  change ‖(L:ℝ)^d‖≤eps*‖(2:ℝ)^L‖ at bound
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at bound
  have big : ((C:ℝ)+1)*(L:ℝ)^d≤(2:ℝ)^L := by
    rw [mul_comm,←le_div_iff₀ (by positivity)]
    simpa [eps,div_eq_mul_inv,mul_comm] using bound
  exact_mod_cast (show (C:ℝ)*(L:ℝ)^d≤(2:ℝ)^L by linarith [show 0≤(L:ℝ)^d by positivity])

theorem eventual_layout_tests (β:ℕ) : ∀ᶠ n:ℕ in atTop,∀M b w:ℕ,
    let L := Nat.clog 2 n
    let ν := Nat.clog 2 L
    let r := groups L ν
    let Q := timeNodes L ν
    let R := band β L
    let lo := lowerEnd Q r R
    n≤M→b≤L^β→w≤L^β→
    2≤r ∧ 32≤R ∧ 6*R≤Q ∧ lo+(R-1)≤Q ∧ (r*r)^Q≤2^(L/128) ∧
    2*(b+w)*((r*r)^Q)^2≤M ∧ 2*Q*r^2≤n ∧
    b*r^2*L*binomialTail Q r lo (R-1)≤(r*r)^Q := by
  filter_upwards [MainSparse.clog_atTop.eventually (size_tests β),
    MainSparse.clog_atTop.eventually (power_vs_exp 64 (β*2)),
    MainSparse.clog_power_eventually 2 2,eventually_ge_atTop 2] with n sched poly tiny n2
  dsimp only at sched ⊢
  intro M b w nM hb hw
  let L := Nat.clog 2 n
  let ν := Nat.clog 2 L
  let r := groups L ν
  let Q := timeNodes L ν
  let R := band β L
  let D := (r*r)^Q
  change 0<ν ∧ 2≤r ∧ 32≤R ∧ 6*R≤Q ∧ 128*ν*Q≤L ∧ L≤256*ν*Q ∧ r^2≤L ∧ (β+3)^2*L≤R^2 ∧ D≤2^(L/128) at sched
  change b≤L^β at hb
  change w≤L^β at hw
  change 64*L^(β*2)≤2^L at poly
  change 2*L^2≤n at tiny
  obtain ⟨v,r2,R32,fit,range,_,rsmall,spread,dim⟩ := sched
  have bandEnd := (window_geometry Q r R r2 (by omega) fit).1
  have tail := tail_test b β L ν Q r R r2 (by omega) fit v (Nat.le_pow_clog (by decide) L) hb rsmall range spread
  have exp : D^4≤2^L := by
    apply (Nat.pow_le_pow_left dim 4).trans
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have div := Nat.div_mul_le_self L 128
    omega
  have low : 8*L^β*D^2≤2^L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    calc
      _ = (64*L^(β*2))*D^4 := by rw [pow_mul]; ring
      _ ≤ (2^L)*(2^L) := Nat.mul_le_mul poly exp
      _ = _ := by ring
  have closer : 2^L≤2*n := by
    have lpos : 0<L := Nat.clog_pos (by decide) n2
    have strict := Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega : 1<n)
    have eq : L-1+1=L := by omega
    calc
      _ = 2*2^(L-1) := by rw [←pow_succ',eq]
      _ ≤ _ := Nat.mul_le_mul_left 2 strict.le
  have bins : 2*(b+w)*D^2≤M := by
    have cmp := Nat.mul_le_mul_right (D^2) (show 2*(b+w)≤4*L^β by omega)
    nlinarith only [cmp,low,closer,nM]
  have qsmall : Q≤L := Nat.div_le_self .. 
  have arms : 2*Q*r^2≤n := by
    have cmp := Nat.mul_le_mul qsmall rsmall
    nlinarith only [cmp,tiny]
  exact ⟨r2,R32,fit,bandEnd,dim,bins,arms,tail⟩

end Paper7.MainLayout

#print axioms Paper7.MainLayout.size_tests
#print axioms Paper7.MainLayout.eventual_layout_tests
