import Paper7.NativeAKSProductCard
import Paper7.NativeAKSIndependent
import Mathlib.Data.Nat.Sqrt

namespace Paper7.NativeAKS
open Polynomial

def collisionDomain (t:ℕ):Finset (ℕ×ℕ):=
  (Finset.range (Nat.sqrt t+1)).product (Finset.range (Nat.sqrt t+1))

theorem residue_collision (r n p:ℕ) (prime:r.Prime) (rn:¬r∣n) (rp:¬r∣p):
    ∃ij∈collisionDomain (residueSet r n p).card,
    ∃kl∈collisionDomain (residueSet r n p).card,
      ij≠kl ∧ n^ij.1*p^ij.2%r=n^kl.1*p^kl.2%r:=by
  have count:(residueSet r n p).card<(collisionDomain (residueSet r n p).card).card:=by
    simp only [collisionDomain,Finset.product_eq_sprod,Finset.card_product,Finset.card_range]
    exact Nat.lt_succ_sqrt _
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to count
    (fun ij _=>residue_represented r n p prime rn rp ij.1 ij.2)

theorem collision_value_bound (n p t:ℕ) (positive:0<n) (small:p≤n) (ij:ℕ×ℕ)
    (mem:ij∈collisionDomain t):n^ij.1*p^ij.2≤n^(2*Nat.sqrt t):=by
  obtain ⟨first,second⟩:=Finset.mem_product.mp mem
  have ib:ij.1≤Nat.sqrt t:=by have:=Finset.mem_range.mp first;omega
  have jb:ij.2≤Nat.sqrt t:=by have:=Finset.mem_range.mp second;omega
  calc
    _≤n^(Nat.sqrt t)*n^(Nat.sqrt t):=Nat.mul_le_mul
      (Nat.pow_le_pow_right positive ib)
      ((Nat.pow_le_pow_left small _).trans (Nat.pow_le_pow_right positive jb))
    _=n^(2*Nat.sqrt t):=by rw [←pow_add,two_mul]

variable {F:Type*} [Field F]
theorem productValues_upper (r n p:ℕ) (prime:r.Prime) [Fact p.Prime] [CharP F p]
    (positive:0<n) (pd:p∣n) (rn:¬r∣n) (rp:¬r∣p) (notpower:¬IsPrimePow n)
    (ζ:F) (primitive:IsPrimitiveRoot ζ r)
    (tested:∀a<r,Introspective r n (linear a:F[X])):
    (productValues ζ ((residueSet r n p).card-1)).card≤n^(2*Nat.sqrt (residueSet r n p).card):=by
  classical
  let G:=residueSet r n p
  obtain ⟨ij,hi,kl,hk,different,residue⟩:=residue_collision r n p prime rn rp
  let m:=n^ij.1*p^ij.2
  let m':=n^kl.1*p^kl.2
  have distinct:m≠m':=fun eq_=>different (nonpower_independent n p positive Fact.out pd notpower eq_)
  let f:F[X]:=X^m-X^m'
  have nonzero:f≠0:=by
    intro zero
    have eq_:(X:F[X])^m=X^m':=sub_eq_zero.mp zero
    have degrees:=congrArg Polynomial.natDegree eq_
    simp only [natDegree_X_pow] at degrees
    exact distinct degrees
  have contained:(productValues ζ (G.card-1)).val⊆f.roots:=by
    intro x hx
    obtain ⟨A,ha,rfl⟩:=Finset.mem_image.mp hx
    have small:∀a∈A,a<r:=by
      intro a mem
      have h:=Finset.mem_range.mp ((Finset.mem_powerset.mp ha) mem)
      have bound:=residueSet_card r n p prime
      change G.card≤r at bound
      omega
    have introN:Introspective r n (linearProduct A:F[X]):=
      linearProduct_introspective A (fun a mem=>tested a (small a mem))
    have introP:Introspective r p (linearProduct A:F[X]):=
      linearProduct_introspective A (fun a _=>prime_introspective p r a)
    have first:((linearProduct A:F[X]).eval ζ)^m=(linearProduct A:F[X]).eval (ζ^m):=
      introspective_mul_index (introspective_pow_index introN ij.1) (introspective_pow_index introP ij.2) ζ primitive.pow_eq_one
    have second:((linearProduct A:F[X]).eval ζ)^m'=(linearProduct A:F[X]).eval (ζ^m'):=
      introspective_mul_index (introspective_pow_index introN kl.1) (introspective_pow_index introP kl.2) ζ primitive.pow_eq_one
    have exponent:ζ^m=ζ^m':=by
      rw [eval_power_mod primitive.pow_eq_one m,eval_power_mod primitive.pow_eq_one m']
      exact congrArg (fun j=>ζ^j) residue
    apply (Polynomial.mem_roots nonzero).mpr
    change f.eval ((linearProduct A:F[X]).eval ζ)=0
    simp only [f,eval_sub,eval_pow,eval_X,first,second,exponent,sub_self]
  have roots:=Polynomial.card_le_degree_of_subset_roots contained
  have degree:f.natDegree≤max m m':=by
    simpa only [f,natDegree_X_pow] using Polynomial.natDegree_sub_le ((X:F[X])^m) ((X:F[X])^m')
  have psmall:p≤n:=Nat.le_of_dvd positive pd
  exact (roots.trans degree).trans (max_le
    (collision_value_bound n p G.card positive psmall ij hi)
    (collision_value_bound n p G.card positive psmall kl hk))

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.productValues_upper
