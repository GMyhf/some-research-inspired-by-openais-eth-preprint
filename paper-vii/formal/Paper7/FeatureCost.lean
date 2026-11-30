import Paper7.FeatureNodeCircuit
import Mathlib.Tactic.GCongr

namespace Paper7.FeatureCost

def charge (r d w : ℕ) := 16*(r+1)*(d+1)^3*2^w

theorem edge_bound (r d w c : ℕ) (hc : c≤r) (hw : c≤w) :
    d*2^c*(c+2)≤2*(r+1)*(d+1)^3*2^w := by
  have hd : d≤(d+1)^3 := le_trans (Nat.le_succ d) (le_self_pow (by omega) (by decide))
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  calc
    d*2^c*(c+2)≤(d+1)^3*2^w*(2*(r+1)) := by gcongr; omega
    _=_ := by ring

theorem affine_bound (r d w c : ℕ) (hw : c≤w) :
    d*2^c*((2*d+1)*(2*r+3))≤6*(r+1)*(d+1)^3*2^w := by
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  calc
    _≤(d+1)*2^w*((2*(d+1))*(3*(r+1))) := by gcongr <;> omega
    _=6*(r+1)*(d+1)^2*2^w := by ring
    _≤_ := Nat.mul_le_mul_right (2^w) (Nat.mul_le_mul_left (6*(r+1))
      (Nat.pow_le_pow_right (by omega : 0<d+1) (by decide : 2≤3)))

theorem bilinear_bound (r d w c o : ℕ) (hw : c≤w) (ho : o≤r) :
    d*2^c*(o+3*d^2+d+2)≤6*(r+1)*(d+1)^3*2^w := by
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  have hi : o+3*d^2+d+2≤6*(r+1)*(d+1)^2 := by nlinarith
  calc
    _≤(d+1)*2^w*(6*(r+1)*(d+1)^2) := by gcongr; omega
    _=_ := by ring

theorem input_bound (r d w c : ℕ) (hw : c≤w) : 3*(d*2^c)≤charge r d w := by
  have hd : d≤(d+1)^3 := le_trans (Nat.le_succ d) (le_self_pow (by omega) (by decide))
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  calc
    _≤3*((d+1)^3*2^w) := by gcongr
    _≤(16*(r+1))*((d+1)^3*2^w) := Nat.mul_le_mul_right _ (by omega)
    _=charge r d w := by unfold charge; ring

theorem total_affine (r d w ca cb c : ℕ) (hra : ca≤r) (hrb : cb≤r)
    (hwa : ca≤w) (hwb : cb≤w) (hwc : c≤w) :
    d*2^ca*(ca+2)+d*2^cb*(cb+2)+d*2^c*((2*d+1)*(2*r+3))≤charge r d w := by
  have h1 := edge_bound r d w ca hra hwa
  have h2 := edge_bound r d w cb hrb hwb
  have h3 := affine_bound r d w c hwc
  calc
    _≤2*(r+1)*(d+1)^3*2^w+2*(r+1)*(d+1)^3*2^w+6*(r+1)*(d+1)^3*2^w :=
      Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _=10*((r+1)*(d+1)^3*2^w) := by ring
    _≤16*((r+1)*(d+1)^3*2^w) := Nat.mul_le_mul_right _ (by decide)
    _=charge r d w := by unfold charge; ring

theorem total_bilinear (r d w ca cb c o : ℕ) (hra : ca≤r) (hrb : cb≤r)
    (hwa : ca≤w) (hwb : cb≤w) (hwc : c≤w) (ho : o≤r) :
    d*2^ca*(ca+2)+d*2^cb*(cb+2)+d*2^c*(o+3*d^2+d+2)≤charge r d w := by
  have h1 := edge_bound r d w ca hra hwa
  have h2 := edge_bound r d w cb hrb hwb
  have h3 := bilinear_bound r d w c o hwc ho
  calc
    _≤2*(r+1)*(d+1)^3*2^w+2*(r+1)*(d+1)^3*2^w+6*(r+1)*(d+1)^3*2^w :=
      Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _=10*((r+1)*(d+1)^3*2^w) := by ring
    _≤16*((r+1)*(d+1)^3*2^w) := Nat.mul_le_mul_right _ (by decide)
    _=charge r d w := by unfold charge; ring

#print axioms total_affine
#print axioms total_bilinear

end Paper7.FeatureCost
