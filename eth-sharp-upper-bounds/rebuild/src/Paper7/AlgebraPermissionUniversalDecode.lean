import Paper7.AlgebraPermissionUniversalSoft
import Mathlib.Data.ZMod.ValMinAbs

/-! Signed centering and the public composite modulus for one original
right-endpoint scalar return. Integer division precedes taking the modulus. -/
namespace Paper7.PermissionUniversalDecode
open Finset PermissionUniversalRight PermissionUniversalSoft FinitePrecision
open scoped Classical BigOperators
variable {U V:Type} [Fintype U] [Fintype V]

theorem growth (n:ℕ):2^n≤(2*n+1).choose (n+1):=by
  induction n with
  | zero=>decide
  | succ n ih=>
    have doubled:(2*n+2).choose (n+1)=2*(2*n+1).choose (n+1):=by
      rw [show 2*n+2=(2*n+1)+1 by omega,Nat.choose_succ_succ',←Nat.choose_symm_half];omega
    have h:(2*n+2).choose (n+1)≤(2*n+3).choose (n+2):=by
      rw [show 2*n+3=(2*n+2)+1 by omega,show n+2=(n+1)+1 by omega,Nat.choose_succ_succ'];exact Nat.le_add_right ..
    rw [doubled] at h;rw [pow_succ];convert (Nat.mul_le_mul_left 2 ih).trans h using 1;ring

theorem sizes (a:ℕ):2^(2^a-1)≤magnitude a ∧ 1+magnitude a≤2^(2*2^a):=by
  have pos:=Nat.two_pow_pos a
  have lower:=growth (2^a-1)
  have eq_:2*(2^a-1)+1=2^(a+1)-1:=by rw [pow_succ];omega
  rw [eq_,Nat.sub_add_cancel (by omega:1≤2^a)] at lower
  refine ⟨lower,?_⟩
  have upper:=Nat.choose_le_two_pow (2^(a+1)-1) (2^a)
  have ep:2*2^a=(2^(a+1)-1)+1:=by rw [pow_succ];omega
  rw [ep,pow_succ];unfold magnitude;have:=Nat.two_pow_pos (2^(a+1)-1);omega

def modulus (a:ℕ):=magnitude a+1

theorem probe_mod (a:ℕ):(coeff a:ZMod (modulus a))=1:=by
  have z:((modulus a:ℕ):ZMod (modulus a))=0:=ZMod.natCast_self _
  rw [modulus,Nat.cast_add,Nat.cast_one] at z
  simp only [coeff,Int.cast_neg,Int.cast_natCast];linear_combination -z

theorem recovers_mod (W:Weights U ℤ) (a:ℕ):
    ((soft W (edge (coeff a)):ℤ):ZMod (modulus a))=((hard W:ℤ):ZMod (modulus a)):=by
  let φ:=Int.castRingHom (ZMod (modulus a))
  have eq_:(fun i j=>φ (edge (coeff a) i j))=(1:Matrix Bool Bool (ZMod (modulus a))):=by
    ext i j;rw [maps,show φ (coeff a)=1 from probe_mod a,edge_one]
  change φ (soft W (edge (coeff a)))=φ (hard W)
  rw [mapped,eq_,identity];simp [hard,map_sum]

theorem center {p:ℕ} (v:ℤ) (small:2*v.natAbs<2^p):((v:Word p).valMinAbs)=v:=by
  have same:((v:Word p).valMinAbs:Word p)=(v:Word p):=ZMod.coe_valMinAbs _
  have div_:=Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp same)
  have h:=ZMod.natAbs_valMinAbs_le (v:Word p)
  obtain ⟨k,hk⟩:=div_
  have vp:-(v.natAbs:ℤ)≤v ∧ v≤(v.natAbs:ℤ):=by rw [Int.natCast_natAbs];exact ⟨neg_abs_le _ ,le_abs_self _⟩
  let z:ℤ:=(v:Word p).valMinAbs
  have zp:-(z.natAbs:ℤ)≤z ∧ z≤(z.natAbs:ℤ):=by rw [Int.natCast_natAbs];exact ⟨neg_abs_le _,le_abs_self _⟩
  change (v-z)=((2^p:ℕ):ℤ)*k at hk
  change z.natAbs≤2^p/2 at h
  have pos:=Nat.two_pow_pos p
  have k0:k=0:=by
    by_contra ne;rcases lt_or_gt_of_ne ne with neg|positive
    · have q:((2^p:ℕ):ℤ)*k≤((2^p:ℕ):ℤ)*(-1):=mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · have q:((2^p:ℕ):ℤ)≤((2^p:ℕ):ℤ)*k:=le_mul_of_one_le_right (by positivity) (by omega)
      omega
  rw [k0,mul_zero] at hk;omega

def read (a k p:ℕ) (w:Word p):ℤ:=(w.valMinAbs/(2:ℤ)^k)%(modulus a:ℕ)

theorem signed (a k p:ℕ) (W:Weights U ℤ) (count:ℕ) (valid:hard W=(count:ℤ))
    (range:count<modulus a) (fit:2*((2:ℤ)^k*soft W (edge (coeff a))).natAbs<2^p):
    read a k p (((2:ℤ)^k*soft W (edge (coeff a)):ℤ):Word p)=count:=by
  rw [read,center _ fit,Int.mul_ediv_cancel_left _ (by positivity:(2:ℤ)^k≠0)]
  have eq_:=(ZMod.intCast_eq_intCast_iff' _ _ _).mp (recovers_mod W a)
  rw [valid] at eq_
  exact eq_.trans (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast range))

#print axioms sizes
#print axioms recovers_mod
#print axioms center
#print axioms signed
end Paper7.PermissionUniversalDecode
