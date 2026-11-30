import Paper7.AlgebraPermissionCoordinateJet
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-! Public unit inversion over a finite free truncated two-adic jet.
The seed uses two real products per residue-degree step, without
iterating through the elements of the residue field. Newton repeatedly
squares the actual residual in the combined (2,z)-kernel. -/
namespace Paper7.PermissionCoordinateUnit
variable {R K:Type} [CommRing R] [Field K] [Fintype K]
def seed (x:R):ℕ→R
  | 0=>1
  | r+1=>let a:=seed x r*x;a*a
def lift (x:R):ℕ→R→R
  | 0,a=>a
  | r+1,a=>let b:=lift x r a;b*(2-x*b)

theorem seed_power (x:R) (r:ℕ):seed x r=x^(2^(r+1)-2):=by
  induction r with
  | zero=>simp [seed]
  | succ r ih=>
    have big:2≤2^(r+1):=by rw [pow_succ];have h:=Nat.two_pow_pos r;omega
    rw [seed,ih,←pow_succ,←pow_add]
    congr 1;rw [pow_succ (2:ℕ) (r+1)];omega

theorem residual (x a:R) (r:ℕ):1-x*lift x r a=(1-x*a)^(2^r):=by
  induction r with
  | zero=>simp [lift]
  | succ r ih=>rw [pow_succ,pow_mul,←ih,lift];ring

def inverse (x:R) (residuePred w ell:ℕ):R:=lift x (Nat.clog 2 (w+ell)) (seed x residuePred)

theorem unit (φ:R→+*K) (z:R) (residuePred w ell:ℕ) (card:Fintype.card K=2^(residuePred+1))
    (ring_width:(2:R)^w=0) (jet_width:z^ell=0)
    (kernel:∀t:R,φ t=0 → ∃b c:R,t=2*b+z*c) (x:R) (regular:φ x≠0):
    x*inverse x residuePred w ell=1:=by
  let a:=seed x residuePred
  have exp:1+(2^(residuePred+1)-2)=Fintype.card K-1:=by
    have two:2≤2^(residuePred+1):=by rw [pow_succ];have h:=Nat.two_pow_pos residuePred;omega
    rw [card];omega
  have seed_ok:φ (1-x*a)=0:=by
    rw [map_sub,map_one,map_mul]
    change 1-φ x*φ (seed x residuePred)=0
    rw [seed_power,map_pow,←pow_succ',Nat.add_comm _ 1,exp,FiniteField.pow_card_sub_one_eq_one _ regular,sub_self]
  obtain ⟨b,c,h⟩:=kernel _ seed_ok
  have nil:(1-x*a)^(w+ell)=0:=by
    rw [h]
    apply (Commute.all (2*b) (z*c)).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (m:=w) (n:=ell)
    · rw [mul_pow,ring_width,zero_mul]
    · rw [mul_pow,jet_width,zero_mul]
    · omega
  have gone:(1-x*a)^(2^(Nat.clog 2 (w+ell)))=0:=pow_eq_zero_of_le (Nat.le_pow_clog (by decide) _) nil
  rw [←residual] at gone;exact (sub_eq_zero.mp gone).symm

#print axioms seed_power
#print axioms residual
#print axioms unit
end Paper7.PermissionCoordinateUnit
