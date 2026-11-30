import Paper7.NativePrimeLogarithm
import IntegerWeightCode

/-! The original D2 single-monomial encoding preserves the whole
integer contraction modulo q. Every returned coefficient counts actual
Boolean assignments and fits precision M+1; the degree cutoff is exact. -/
namespace Paper7.NativeIntegerMonomial
open NativePrimeLogarithm NativeComplexity.IntegerWeightCode
open scoped BigOperators

def residue (q:ℕ) (z:ℤ):ℕ:=(z:ZMod q).val
def exponent (q:ℕ) (z:ℤ):ℕ:=logarithm q (generator q) (residue q z)

theorem exponent_bound (q:ℕ) (prime:q.Prime) (z:ℤ) (pos:0<residue q z):exponent q z≤q-2:=by
  letI:Fact q.Prime:=⟨prime⟩
  have h:exponent q z<q-1:=(logarithm_ok q (generator q) (residue q z) (generator_ok q prime).2.2 pos (ZMod.val_lt _)).1
  omega

theorem exponent_value (q:ℕ) (prime:q.Prime) (z:ℤ) (pos:0<residue q z):
    (generator q:ZMod q)^exponent q z=(z:ZMod q):=by
  letI:Fact q.Prime:=⟨prime⟩
  have h:= (logarithm_ok q (generator q) (residue q z) (generator_ok q prime).2.2 pos (ZMod.val_lt _)).2
  rw [power_mod] at h
  apply ZMod.val_injective
  rw [←Nat.cast_pow,ZMod.val_natCast]
  exact h

theorem degree_bound (q:ℕ) (prime:q.Prime) (weights:Fin v→ℤ)
    (good:∀i,0<residue q (weights i)):
    (∑i,exponent q (weights i))≤v*(q-2):=by
  calc
    (∑i,exponent q (weights i))≤∑_i:Fin v,(q-2):=Finset.sum_le_sum (fun i _=>exponent_bound q prime _ (good i))
    _=v*(q-2):=by simp

def code (q:ℕ) (prime:q.Prime) (weights:Fin v→ℤ):Option (Fin (1+v*(q-2))):=
  if h:∀i,0<residue q (weights i) then
    some ⟨∑i,exponent q (weights i),by have:=degree_bound q prime weights h;omega⟩
  else none

theorem code_value (q:ℕ) (prime:q.Prime) (weights:Fin v→ℤ):
    (code q prime weights).elim (0:ZMod q) (fun j=>(generator q:ZMod q)^j.val)=
      ∏i,(weights i:ZMod q):=by
  letI:Fact q.Prime:=⟨prime⟩
  unfold code
  split_ifs with good
  · simp only [Option.elim_some]
    rw [←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun i _=>exponent_value q prime (weights i) (good i))
  · simp only [Option.elim_none]
    obtain ⟨i,hi⟩:=not_forall.mp good
    have zero:(weights i:ZMod q)=0:=(ZMod.val_eq_zero _).mp (by change residue q (weights i)=0;omega)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) zero).symm

def coefficients (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ)
    (j:Fin (1+v*(q-2))):ℕ:=
  histogram Finset.univ (fun σ=>code q prime (fun i=>weights i σ)) j

theorem coefficient_bound (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ)
    (j:Fin (1+v*(q-2))):coefficients q prime weights j≤2^M:=by
  have h:=histogram_le_card Finset.univ (fun σ=>code q prime (fun i=>weights i σ)) j
  simpa only [coefficients,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h

theorem precision (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ)
    (j:Fin (1+v*(q-2))):coefficients q prime weights j<2^(M+1):=by
  have upper:=coefficient_bound q prime weights j
  have pos:=Nat.two_pow_pos M
  rw [pow_succ];omega

def contraction (weights:Fin v→(Fin M→Bool)→ℤ):ℤ:=∑σ,∏i,weights i σ

theorem evaluate (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ):
    (∑j:Fin (1+v*(q-2)),(coefficients q prime weights j:ZMod q)*(generator q:ZMod q)^j.val)=
      (contraction weights:ZMod q):=by
  unfold coefficients
  rw [histogram_eval]
  simp only [code_value,contraction,Int.cast_sum,Int.cast_prod]

end Paper7.NativeIntegerMonomial
#print axioms Paper7.NativeIntegerMonomial.precision
#print axioms Paper7.NativeIntegerMonomial.evaluate
