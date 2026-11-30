import Paper7.FinitePrecisionMeshRatio
import Mathlib.Data.Nat.Choose.Bounds

/-! The exact signed derivative ratio at the right endpoint of the source
mesh, first over the integers and then inside every actual recipient word. -/
namespace Paper7.PermissionUniversalRight
open Finset FinitePrecision NativePackets NativeCauchy MeshRatio TruncatedProbeMenu
open scoped BigOperators
variable {m a:ℕ} {R:Type} [CommRing R]

def magnitude (a:ℕ):ℕ:=(2^(a+1)-1).choose (2^a)
def coeff (a:ℕ):ℤ:=-(magnitude a:ℤ)

theorem invariant (m i:ℕ) (hi:i<2^m):
    (-1:ℤ)^i*((2^m-1).choose i:ℤ)*oddDen (i:Word m)=oddDen (0:Word m):=by
  induction i with
  | zero=>simp
  | succ i ih=>
    let n:=2^m-1
    have lt:i<2^m:=by omega
    have val:(i:Word m).val=i:=by rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt]
    have adj:=odd_adjacent (i:Word m) (by rw [val];exact hi)
    rw [val] at adj
    have ch:=congrArg (fun t:ℕ=>(t:ℤ)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub (show i≤n by dsimp [n];omega)] at ch
    have nz:(i+1:ℤ)≠0:=by positivity
    have ncast:(n:ℤ)=(2^m:ℕ)-1:=by dsimp [n];rw [Nat.cast_sub (Nat.one_le_two_pow),Nat.cast_one]
    have step:(n.choose (i+1):ℤ)*oddDen ((i:Word m)+1)=-(n.choose i:ℤ)*oddDen (i:Word m):=by
      apply mul_left_cancel₀ nz
      calc ((i:ℤ)+1)*((n.choose (i+1):ℤ)*oddDen ((i:Word m)+1))=((n.choose (i+1):ℤ)*(i+1))*oddDen ((i:Word m)+1):=by ring
           _=((n.choose i:ℤ)*((n:ℤ)-i))*oddDen ((i:Word m)+1):=by rw [ch]
           _=(i+1)*(-(n.choose i:ℤ)*oddDen (i:Word m)):=by rw [ncast];linear_combination (n.choose i:ℤ)*adj
    change (-1:ℤ)^(i+1)*(n.choose (i+1):ℤ)*oddDen ((i+1:ℕ):Word m)=_
    rw [Nat.cast_add,Nat.cast_one,pow_succ,show (-1:ℤ)^i*(-1)*(n.choose (i+1):ℤ)*oddDen ((i:Word m)+1)=
      -((-1:ℤ)^i)*((n.choose (i+1):ℤ)*oddDen ((i:Word m)+1)) by ring,step]
    have prior:=ih lt;change (-1:ℤ)^i*(n.choose i:ℤ)*oddDen (i:Word m)=_ at prior
    linear_combination prior

theorem derivative (ha:0<a):oddDen (last (a+1))=coeff a*oddDen (origin a):=by
  let n:=2^(a+1)-1
  have pos:0<2^(a+1):=Nat.two_pow_pos _
  have first:=invariant (a+1) n (by dsimp [n];omega)
  have endSign:(-1:ℤ)^n = -1:=by
    change (-1:ℤ)^(2^(a+1)-1)=_
    rw [show 2^(a+1)-1=2*(2^a-1)+1 by rw [pow_succ];have:=Nat.two_pow_pos a;omega,pow_succ,pow_mul];simp
  rw [endSign,Nat.choose_self,Nat.cast_one,mul_one] at first
  have center:=invariant (a+1) (2^a) (by rw [pow_succ];have:=Nat.two_pow_pos a;omega)
  have centerSign:(-1:ℤ)^(2^a)=1:=by obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne';rw [pow_succ 2 b,Nat.mul_comm,pow_mul];simp
  rw [centerSign,one_mul] at center
  change oddDen (n:Word (a+1))= -((n.choose (2^a):ℕ):ℤ)*oddDen ((2^a:ℕ):Word (a+1))
  change -1*oddDen (n:Word (a+1))=oddDen (0:Word (a+1)) at first
  linear_combination center-first

theorem odd (ha:0<a):Odd (coeff a):=by
  have h:=denominator_odd_part (last (a+1));rw [derivative ha,Int.odd_mul] at h;exact h.1

theorem probe_right (φ:Base→+*R) (ha:0<a):probe R (origin a) (last (a+1)) (last (a+1)) 0=(coeff a:R):=by
  have unit:IsUnit (oddDen (origin a):R):=by simpa using (base_odd _ (denominator_odd_part (origin a))).map φ
  rw [diagonal,derivative ha,Int.cast_mul,mul_left_comm,Ring.inverse_mul_cancel _ unit,mul_one]

theorem node_right:node (origin a) (last (a+1))=(2^a:ℕ)-1:=by
  rw [node,gap,last_val,origin_val,Nat.cast_sub (Nat.one_le_two_pow),Nat.cast_one,pow_succ];push_cast;ring

theorem active (ha:0<a):ModeLabels.Active 0 (last (a+1)):=by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  refine ⟨(2^b:ℕ)-1,?_⟩;rw [node_right,pow_succ 2 b];push_cast;ring

theorem shift (G:Layout a m) (φ:Base→+*R) (ha:0<a) {k:Fin m} (i:Fin (G.rows k)) (j:Fin (G.cols k)):
    probe R (origin a) (last (a+1)) (address G i j) 0=
      if (G.rowSlot k i).val=0 ∧ (G.colSlot k j).val=2^a-1 then (coeff a:R) else 0:=by
  have iff_ : last (a+1)=address G i j ↔ (G.rowSlot k i).val=0 ∧ (G.colSlot k j).val=2^a-1:=by
    have h:=address_gap G i j;have r:=(G.rowSlot k i).isLt;have c:=(G.colSlot k j).isLt
    constructor
    · intro he;rw [←he,node_right] at h;omega
    · rintro ⟨hr,hc⟩;apply ZMod.val_injective (2^(a+1));rw [last_val];rw [node,gap,origin_val,hr,hc] at h
      have:=Nat.two_pow_pos a;have per:2^(a+1)=2^a*2:=pow_succ ..;omega
  split
  next yes=>rw [←iff_.mpr yes];exact probe_right φ ha
  next no=>exact offDiagonal _ _ _ (fun he=>no (iff_.mp he))

#print axioms derivative
#print axioms odd
#print axioms probe_right
#print axioms shift
end Paper7.PermissionUniversalRight
