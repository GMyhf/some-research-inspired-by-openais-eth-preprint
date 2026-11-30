import Paper7.NativeMersennePermanent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Binary order of the actual rational permanent. All odd numerators
and odd denominators are allowed, independently at every entry. -/
noncomputable section
namespace Paper7.NativeMersenne
open Matrix
open scoped BigOperators

def localOrder:Subring ℚ where
  carrier:={z|0≤padicValRat 2 z}
  zero_mem':=by simp
  one_mem':=by simp
  add_mem':=by
    intro x y hx hy;change 0≤padicValRat 2 x at hx;change 0≤padicValRat 2 y at hy
    change 0≤padicValRat 2 (x+y)
    by_cases z:x+y=0
    · simp [z]
    · exact (le_min hx hy).trans (padicValRat.min_le_padicValRat_add z)
  mul_mem':=by
    intro x y hx hy;change 0≤padicValRat 2 x at hx;change 0≤padicValRat 2 y at hy
    change 0≤padicValRat 2 (x*y)
    by_cases xz:x=0
    · simp [xz]
    by_cases yz:y=0
    · simp [yz]
    rw [padicValRat.mul xz yz];omega
  neg_mem':=by intro x hx;change 0≤padicValRat 2 (-x);simpa only [padicValRat.neg] using hx

def oddFraction (x:ℚ):Prop:=∃a b:ℤ,Odd a ∧ Odd b ∧ x=(a:ℚ)/(b:ℚ)

theorem half_difference (x:ℚ) (odd_:oddFraction x):∃e:localOrder,x=1+2*(e:ℚ):=by
  obtain ⟨a,b,⟨u,hu⟩,⟨v,hv⟩,val_⟩:=odd_
  have bn:b≠0:=by omega
  have bq:(b:ℚ)≠0:=by exact_mod_cast bn
  have good:padicValRat 2 (b:ℚ)=0:=by
    have nd:¬(2:ℤ)∣b:=by omega
    simp only [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd (p:=2) nd,Int.natCast_zero]
  let z:ℚ:=((u-v:ℤ):ℚ)/(b:ℚ)
  have int_:z∈localOrder:=by
    change 0≤padicValRat 2 (((u-v:ℤ):ℚ)/(b:ℚ))
    by_cases zero:u-v=0
    · simp [zero]
    · rw [padicValRat.div (by exact_mod_cast zero) bq,good,sub_zero,padicValRat.of_int]
      exact Int.natCast_nonneg _
  refine ⟨⟨z,int_⟩,?_⟩
  change x=1+2*(((u-v:ℤ):ℚ)/(b:ℚ))
  rw [val_];field_simp
  push_cast;have eq: a=b+2*(u-v):=by omega
  exact_mod_cast eq

theorem dominant (x y:ℚ) (nx:x≠0) (hy:y=0∨padicValRat 2 x<padicValRat 2 y):
    x+y≠0 ∧ padicValRat 2 (x+y)=padicValRat 2 x:=by
  rcases hy with rfl|small
  · simpa only [add_zero,and_true] using nx
  by_cases yz:y=0
  · simpa only [yz,add_zero,and_true] using nx
  have nz:x+y≠0:=by
    intro eq;have neg:y= -x:=(eq_neg_iff_add_eq_zero).mpr (add_comm y x ▸ eq)
    rw [neg,padicValRat.neg] at small;exact small.false
  exact ⟨nz,(padicValRat.add_eq_min nz nx yz small.ne).trans (min_eq_left small.le)⟩

theorem valuation (j:ℕ) (G:Matrix (Fin (2^j-1)) (Fin (2^j-1)) ℚ) (odd_:∀i h,oddFraction (G i h)):
    G.permanent≠0 ∧ padicValRat 2 G.permanent=(order (2^j-1):ℤ):=by
  classical
  let k:=2^j-1
  choose E hE using fun i h=>half_difference (G i h) (odd_ i h)
  obtain ⟨z,id⟩:=source_order j E
  have lift : (localOrder.subtype (Matrix.permanent (of fun i h=>1+2*E i h)))=G.permanent:=by
    simp only [Matrix.permanent,map_sum,map_prod,Matrix.of_apply]
    apply Finset.sum_congr rfl;intro σ _;apply Finset.prod_congr rfl;intro i _
    simpa only [map_add,map_mul,map_one,map_ofNat,Subring.coe_subtype] using (hE (σ i) i).symm
  have Q:G.permanent=(k.factorial:ℚ)+(2:ℚ)^(order k+1)*(z:ℚ):=by
    rw [←lift,id];simp only [map_add,map_mul,map_pow,map_natCast,map_ofNat,Subring.coe_subtype];rfl
  have factorial:(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have fact:padicValRat 2 (k.factorial:ℚ)=(order k:ℤ):=padicValRat.of_nat
  have power:padicValRat 2 ((2:ℚ)^(order k+1))=order k+1:=by
    rw [padicValRat.pow (by norm_num: (2:ℚ)≠0),show padicValRat 2 (2:ℚ)=1 from padicValRat.self (p:=2) (by decide)];push_cast;ring
  have small:(2:ℚ)^(order k+1)*(z:ℚ)=0 ∨ padicValRat 2 (k.factorial:ℚ)<padicValRat 2 ((2:ℚ)^(order k+1)*(z:ℚ)):=by
    by_cases zz:(z:ℚ)=0
    · exact Or.inl (by rw [zz,mul_zero])
    · have good:0≤padicValRat 2 (z:ℚ):=z.property
      right;rw [padicValRat.mul (by positivity) zz,fact,power];omega
  obtain ⟨nonzero,ord⟩:=dominant _ _ factorial small
  rw [Q];exact ⟨nonzero,ord.trans fact⟩
end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.valuation
