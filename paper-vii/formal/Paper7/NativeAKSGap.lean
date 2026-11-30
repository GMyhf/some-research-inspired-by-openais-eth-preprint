import Paper7.NativeAKSCollision

namespace Paper7.NativeAKS
open Polynomial

theorem exponent_gap (L t:ℕ) (positive:0<L) (large:16*L^2<t):
    2*Nat.sqrt t*L<t-1:=by
  have root:4*L≤Nat.sqrt t:=Nat.le_sqrt'.mpr (by nlinarith)
  have square:=Nat.sqrt_le' t
  have rootpos:0<Nat.sqrt t:=by omega
  have product:0<Nat.sqrt t*L:=Nat.mul_pos rootpos positive
  have mul:=Nat.mul_le_mul_left (Nat.sqrt t) root
  have tpos:0<t:=by omega
  have sub:t-1+1=t:=Nat.sub_add_cancel tpos
  nlinarith

theorem value_gap (n L t:ℕ) (positive:0<L) (size:n≤2^L) (large:16*L^2<t):
    n^(2*Nat.sqrt t)<2^(t-1):=by
  have sizepow:=Nat.pow_le_pow_left size (2*Nat.sqrt t)
  rw [←pow_mul] at sizepow
  have exp:L*(2*Nat.sqrt t)<t-1:=by simpa only [Nat.mul_comm L] using exponent_gap L t positive large
  exact sizepow.trans_lt ((Nat.pow_lt_pow_iff_right (by decide:1<2)).mpr exp)

variable {F:Type*} [Field F]
theorem introspective_primePower (r n p L:ℕ) (prime:r.Prime) [Fact p.Prime] [CharP F p]
    (large:1<n) (pd:p∣n) (rn:¬r∣n) (rp:¬r∣p) (pbig:r<p)
    (positive:0<L) (size:n≤2^L)
    (avoid:∀a,0<a→a≤orderBudget L→¬r∣n^a-1)
    (ζ:F) (primitive:IsPrimitiveRoot ζ r)
    (tested:∀a<r,Introspective r n (linear a:F[X])):IsPrimePow n:=by
  by_contra notpower
  have card:=productValues_card r n p prime rn rp pbig ζ primitive tested
  have upper:=productValues_upper r n p prime (by omega) pd rn rp notpower ζ primitive tested
  rw [card] at upper
  have glarge:=residueSet_large r n p (orderBudget L) prime large rn rp avoid
  exact (value_gap n L (residueSet r n p).card positive size glarge).not_ge upper

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.introspective_primePower
