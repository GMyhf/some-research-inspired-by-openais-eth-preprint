import Paper7.CircuitSparseWords
import Paper7.NativeBinaryWords

/-! A polynomial-bit certificate for the exact source remainder.
The quotient fits the original n bits even when the input modulus is
much larger than the YES word. A widened multiplication and addition
never wrap, including on malformed candidate quotient guesses. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueCertificate
open FiniteThreshold ReductionLanguages

theorem modulo (p r : ℕ) (positive : 0<p) (y : Fin n→Bool) :
    number y%p=r ↔ r<p ∧ ∃z : Fin n→Bool,p*number z+r=number y := by
  constructor
  · intro h
    have bound: number y/p<2^n:=(Nat.div_le_self ..).trans_lt (number_lt y)
    obtain ⟨z,eq⟩:=number_surjective n (number y/p) bound
    exact ⟨h ▸ Nat.mod_lt _ positive,z,by rw [eq,←h,Nat.add_comm];exact Nat.mod_add_div _ _⟩
  · rintro ⟨small,z,eq⟩
    rw [←eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]

theorem question (L : Language) (k n d p r : ℕ) : Sparse.residueQuestion L k n d p r ↔
    n≤d^k ∧ 1<p ∧ r<p ∧ ∃y z : Fin n→Bool,L ⟨n,y⟩ ∧ p*number z+r=number y := by
  constructor
  · rintro ⟨guard,prime,⟨y,yes,res⟩⟩
    obtain ⟨lt,z,cmp⟩:=(modulo p r (by omega) y).mp res
    exact ⟨guard,prime,lt,y,z,yes,cmp⟩
  · rintro ⟨guard,prime,lt,y,z,yes,cmp⟩
    exact ⟨guard,prime,y,yes,(modulo p r (by omega) y).mpr ⟨lt,z,cmp⟩⟩

def width (s : ℕ) := 2*s+1
theorem fits (s p z r : ℕ) (hp : p<2^s) (hz : z<2^s) (hr : r<2^s) :
    p*z+r<2^width s := by
  let R:=(2:ℕ)^s
  have hR : 0<R:=Nat.two_pow_pos _
  have bound:=Nat.mul_le_mul hp.le hz.le
  change p*z≤R*R at bound
  change r<R at hr
  have cap : R≤R*R:=Nat.le_mul_of_pos_right _ hR
  change p*z+r<2^(2*s+1)
  rw [pow_succ,two_mul s,pow_add]
  change p*z+r<R*R*2
  omega
theorem low (s t : ℕ) (h : t<2^s) : t<2^width s := h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold width;omega))
end Paper7.CircuitLanguages.Preparation.ResidueCertificate
#print axioms Paper7.CircuitLanguages.Preparation.ResidueCertificate.question
#print axioms Paper7.CircuitLanguages.Preparation.ResidueCertificate.fits
