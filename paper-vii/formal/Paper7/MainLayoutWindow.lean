import Paper7.MainLayoutConcentration
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The canonical integer window of omitted swap characters. It gives
the printed tail denominator after translation from the binomial count. -/

namespace Paper7.MainLayout

noncomputable def lowerEnd (Q r R:ℕ) :=
  ⌊(Q:ℝ)*minusFraction r-((R:ℝ)-1)/2⌋₊

theorem minus_fraction_eq (r:ℕ) (rp:0<r) : minusFraction r=((r:ℝ)-1)/(2*r) := by
  obtain ⟨z,hz⟩ := r.even_mul_pred_self
  have twice : (minusCount r)*2=r*(r-1) := by dsimp [minusCount]; omega
  have cast : (minusCount r:ℝ)*2=(r:ℝ)*((r:ℝ)-1) := by
    have h : (minusCount r:ℝ)*2=(r:ℝ)*((r-1:ℕ):ℝ) := by exact_mod_cast twice
    simpa [Nat.cast_sub (by omega : 1≤r)] using h
  dsimp [minusFraction]
  push_cast
  field_simp
  nlinarith [congrArg (fun u:ℝ => u*r) cast]

theorem window_geometry (Q r R:ℕ) (r2:2≤r) (width:4≤R) (fits:6*R≤Q) :
    lowerEnd Q r R+(R-1)≤Q ∧
    ∀j:ℕ,¬(lowerEnd Q r R≤j ∧ j≤lowerEnd Q r R+(R-1))→
      (R:ℝ)/4≤|(j:ℝ)-Q*minusFraction r| := by
  let m := (Q:ℝ)*minusFraction r
  let a := m-((R:ℝ)-1)/2
  have rp : (0:ℝ)<r := by exact_mod_cast (by omega : 0<r)
  have large : (2:ℝ)≤r := by exact_mod_cast r2
  have fp : (1:ℝ)/4≤minusFraction r := by
    rw [minus_fraction_eq _ (by omega),le_div_iff₀ (by positivity)]
    linarith
  have half : minusFraction r≤1/2 := by
    rw [minus_fraction_eq _ (by omega),div_le_iff₀ (by positivity)]
    linarith
  have low := mul_le_mul_of_nonneg_left fp (Nat.cast_nonneg Q)
  have hi := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg Q)
  change (Q:ℝ)*(1/4)≤m at low
  change m≤(Q:ℝ)*(1/2) at hi
  have wide : (4:ℝ)≤R := by exact_mod_cast width
  have inQ : 6*(R:ℝ)≤Q := by exact_mod_cast fits
  have haveFloor : (lowerEnd Q r R:ℝ)≤a := Nat.floor_le (show 0≤a by dsimp [a]; linarith)
  have after : a<(lowerEnd Q r R:ℝ)+1 := Nat.lt_floor_add_one a
  have cast : ((R-1:ℕ):ℝ)=R-1 := by rw [Nat.cast_sub (by omega : 1≤R),Nat.cast_one]
  constructor
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add,cast]
    dsimp [a] at haveFloor
    linarith
  · intro j outside
    apply le_abs.mpr
    by_cases left:j<lowerEnd Q r R
    · right
      have jlow : (j:ℝ)<lowerEnd Q r R := by exact_mod_cast left
      dsimp [a] at haveFloor
      change (R:ℝ)/4≤ -(j-m)
      linarith
    · left
      have jbig : lowerEnd Q r R+(R-1)<j := by omega
      have right : lowerEnd Q r R+R≤j := by omega
      have z : (lowerEnd Q r R:ℝ)+(R:ℝ)≤j := by exact_mod_cast right
      dsimp [a] at after
      change (R:ℝ)/4≤j-m
      linarith

theorem window_tail (Q r R:ℕ) (r2:2≤r) (wide:4≤R) (fits:6*R≤Q) :
    (binomialTail Q r (lowerEnd Q r R) (R-1):ℝ)≤
      ((r*r:ℕ):ℝ)^Q*(2*Real.exp (-(R:ℝ)^2/(8*Q))) := by
  have bound := physical_concentration Q r (lowerEnd Q r R) (R-1) (by omega) (by omega) (R/4)
    (by positivity) (fun j _ => (window_geometry Q r R r2 wide fits).2 j)
  convert bound using 3
  congr 1
  ring

theorem tail_test (b β L ν Q r R:ℕ) (r2:2≤r) (wide:4≤R) (fits:6*R≤Q)
    (vp:0<ν) (upper:L≤2^ν) (bnd:b≤L^β) (square:r^2≤L)
    (qbound:128*ν*Q≤L) (spread:(β+3)^2*L≤R^2) :
    b*r^2*L*binomialTail Q r (lowerEnd Q r R) (R-1)≤(r*r)^Q := by
  have qpos : (0:ℝ)<Q := by exact_mod_cast (by omega : 0<Q)
  have expo : 16*((β:ℝ)+3)^2*ν≤(R:ℝ)^2/(8*Q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have a : 128*(ν:ℝ)*Q≤L := by exact_mod_cast qbound
    have c : ((β:ℝ)+3)^2*L≤(R:ℝ)^2 := by exact_mod_cast spread
    nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg ((β:ℝ)+3))]
  let J := (β+2)*ν
  have threshold : J+1≤16*(β+3)^2*ν := by
    have ii : β+3≤(β+3)^2 := Nat.le_self_pow (by omega) _
    dsimp [J]
    nlinarith [Nat.mul_le_mul_right ν ii]
  have jexp : (2:ℝ)^(J+1)≤Real.exp ((R:ℝ)^2/(8*Q)) := by
    apply le_trans _ (Real.exp_le_exp.mpr ((show (J+1:ℕ)≤16*((β:ℝ)+3)^2*ν by exact_mod_cast threshold).trans expo))
    rw [show ((J+1:ℕ):ℝ)=(J+1:ℕ)*(1:ℝ) by simp,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
  have numeric : b*r^2*L≤2^J := by
    calc
      _ ≤ L^β*L*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul bnd square)
      _ = L^(β+2) := by rw [pow_add]; ring
      _ ≤ (2^ν)^(β+2) := Nat.pow_le_pow_left upper _
      _ = _ := by rw [←pow_mul,Nat.mul_comm]
  let N := (r*r)^Q
  let count := binomialTail Q r (lowerEnd Q r R) (R-1)
  let H := b*r^2*L
  have pay : (H:ℝ)*2≤Real.exp ((R:ℝ)^2/(8*Q)) := by
    have le : (H:ℝ)≤(2:ℝ)^J := by exact_mod_cast numeric
    exact (mul_le_mul_of_nonneg_right le (by norm_num)).trans ((pow_succ ..).symm.le.trans jexp)
  have tail := window_tail Q r R r2 wide fits
  have eqexp : -(R:ℝ)^2/(8*Q) = -((R:ℝ)^2/(8*Q)) := by ring
  rw [eqexp,Real.exp_neg] at tail
  have rearr : (count:ℝ)*Real.exp ((R:ℝ)^2/(8*Q))≤N*2 := by
    apply (le_div_iff₀ (Real.exp_pos _)).mp
    simpa [count,N,div_eq_mul_inv,mul_assoc] using tail
  have done : (↑H:ℝ)*count≤N := by
    have h := (mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg count)).trans rearr
    linarith only [h]
  exact_mod_cast done

end Paper7.MainLayout

#print axioms Paper7.MainLayout.window_geometry
#print axioms Paper7.MainLayout.tail_test
