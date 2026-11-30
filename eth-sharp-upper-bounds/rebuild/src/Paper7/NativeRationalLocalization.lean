import Paper7.NativeMersenneReduction
import Paper7.NativeRationalUnique

noncomputable section
namespace Paper7.NativeRational
open TruncatedProbeMenu NativeCauchy
open scoped BigOperators

def localScaled (b t:ℕ) (a d:ℤ):Base:=((2:Base)^(b-t)*(a:Base))*Ring.inverse (d:Base)

theorem local_rational (b t:ℕ) (a d:ℤ) (tb:t≤b) (odd_:Odd d):
    rationalMap (localScaled b t a d)=(2:ℚ)^b*((a:ℚ)/((2:ℚ)^t*(d:ℚ))):=by
  have dn:d≠0:=by obtain ⟨j,hj⟩:=odd_;omega
  have dq:(d:ℚ)≠0:=by exact_mod_cast dn
  have inv:rationalMap (Ring.inverse (d:Base))=(d:ℚ)⁻¹:=by
    rw [NativeMersenne.unit_inverse rationalMap _ (base_odd d odd_),map_intCast,Ring.inverse_eq_inv]
  simp only [localScaled,map_mul,map_pow,map_ofNat,map_intCast,inv]
  have split:(2:ℚ)^b=(2:ℚ)^(b-t)*(2:ℚ)^t:=by rw [←pow_add,Nat.sub_add_cancel tb]
  rw [split]
  field_simp

theorem local_reduction (P b t:ℕ) (a d:ℤ) (odd_:Odd d):
    reduce P (localScaled b t a d)=((2:ZMod (2^P))^(b-t)*(a:ZMod (2^P)))*Ring.inverse (d:ZMod (2^P)):=by
  simp only [localScaled,map_mul,map_pow,map_ofNat,map_intCast,
    NativeMersenne.unit_inverse (reduce P) _ (base_odd d odd_)]

def rationalContraction {V S:Type*} [Fintype V] [Fintype S] (c:V→S→ℚ):ℚ:=∑s,∏v,c v s
def localizedContraction {V S:Type*} [Fintype V] [Fintype S] (c:V→S→Base):Base:=∑s,∏v,c v s

theorem scaled_contraction {V S:Type*} [Fintype V] [Fintype S]
    (b:V→ℕ) (t:V→S→ℕ) (a d:V→S→ℤ)
    (tb:∀v s,t v s≤b v) (odd_:∀v s,Odd (d v s)):
    rationalMap (localizedContraction (fun v s=>localScaled (b v) (t v s) (a v s) (d v s)))=
      (2:ℚ)^(∑v,b v)*rationalContraction (fun v s=>(a v s:ℚ)/((2:ℚ)^(t v s)*(d v s:ℚ))):=by
  classical
  simp only [localizedContraction,rationalContraction,map_sum,map_prod]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [local_rational _ _ _ _ (tb _ _) (odd_ _ _)]
  rw [Finset.prod_mul_distrib,←Finset.prod_pow_eq_pow_sum]

theorem integer_reduction {V S:Type*} [Fintype V] [Fintype S] (P:ℕ) (x:V→S→Base) (c:V→S→ℤ)
    (local_:∀v s,(c v s:ZMod (2^P))=reduce P (x v s)):
    ((∑s,∏v,c v s:ℤ):ZMod (2^P))=reduce P (localizedContraction x):=by
  simp only [localizedContraction,map_sum,map_prod,Int.cast_sum,Int.cast_prod,local_]

theorem residue_congruence (P r:ℕ) (x:Base) (a:ℤ) (b:ℕ) (bp:0<b)
    (rat:rationalMap x=(a:ℚ)/b) (res:(r:ZMod (2^P))=reduce P x):
    (2^P:ℤ)∣(r:ℤ)*b-a:=by
  have bq:(b:ℚ)≠0:=by exact_mod_cast Nat.ne_of_gt bp
  have identity:x*(b:Base)=(a:Base):=by
    apply rationalMap_injective
    rw [map_mul,map_natCast,map_intCast,rat,div_mul_cancel₀ _ bq]
  have cast_:(r:ZMod (2^P))*(b:ZMod (2^P))=(a:ZMod (2^P)):=by
    rw [res,←map_natCast (reduce P) b,←map_mul,identity,map_intCast]
  have h:((2^P:ℕ):ℤ)∣(r:ℤ)*b-a:=(ZMod.intCast_zmod_eq_zero_iff_dvd ((r:ℤ)*b-a) (2^P)).mp (by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero] using cast_)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end Paper7.NativeRational
#print axioms Paper7.NativeRational.scaled_contraction
#print axioms Paper7.NativeRational.residue_congruence
