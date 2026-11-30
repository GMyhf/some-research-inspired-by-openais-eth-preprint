import Paper7.FinitePrecisionHermiteMagnitude
import Paper7.FinitePrecisionHermiteWord

/-! A public sufficient two's-complement length, polynomial in the
binary input height, node count, and maximum local multiplicity. -/

namespace Paper7.HermiteEmitter

open Expr BinaryPanel WordSimulation Polynomial
open scoped BigOperators Polynomial

variable {Q H:ℕ} (x:Fin Q→ℤ) (n:Fin Q→ℕ) (i:Fin Q) {A:ℤ} (hA:2≤A) (hx:∀h,|x h|≤A)
include hA hx

theorem nodal_bounded_atoms (Y:Expr) (hy:Bounded A Y) : Bounded A (nodalExpr x n i Y) := by
  apply product_bounded hA
  intro h;by_cases e:h=i
  · rw [if_pos e];change |(1:ℤ)|≤A;simp;omega
  · rw [if_neg e];apply power_bounded hA;exact ⟨hy,hx h⟩

theorem den_bounded_atoms : Bounded A (denExpr x n i) := nodal_bounded_atoms x n i hA hx _ (hx i)

theorem local_bounded_atoms (j:ℕ) : Bounded A (localExpr x n i j) := by
  have d:=den_bounded_atoms x n i hA hx
  have e:Bounded A (delta x n i):=⟨d,nodal_bounded_atoms x n i hA hx _ ⟨hx i,trivial⟩⟩
  refine ⟨power_bounded hA .symbol trivial j,total_bounded hA _ _ ?_⟩
  intro q;exact ⟨power_bounded hA _ d _,power_bounded hA _ e _⟩

omit hA hx

def heightExponent (Q H b:ℕ) := (b+H+2)*(2*rowSize Q H+H+1)
def outputWidth (Q H b:ℕ) := heightExponent Q H b+2

variable (bounded:∀h,n h≤H) (b:ℕ) (bitsIn:∀h,|x h|≤(2:ℤ)^b)
include bounded bitsIn

theorem magnitude (j:Fin (n i)) : |(emit x n i j.val).1|≤(2:ℤ)^heightExponent Q H b ∧
    |(emit x n i j.val).2|≤(2:ℤ)^heightExponent Q H b := by
  let A:ℤ:=2^(b+H+2)
  have hA:2≤A:=by change (2:ℤ)^1≤2^(b+H+2);exact pow_le_pow_right₀ (by decide) (by omega)
  have hAb:1≤A:=by omega
  have low (h):|x h|≤A:=(bitsIn h).trans (pow_le_pow_right₀ (by decide) (by omega))
  have len:(n i:ℤ)≤A:=by
    have z:H≤2^(b+H+2):=H.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    dsimp only [A];exact_mod_cast (bounded i).trans z
  let P:=localExpr x n i j.val
  let C:=nodalExpr x n i (.value 0)
  let D:=(denExpr x n i).power (n i+1)
  have p:=local_size x n bounded i j
  have c:=((nodal_size x n bounded i (.value 0) (by decide)).trans base_le_row)
  have d:=denominator_size x n bounded i
  have valC:=scalar_zero_bound hA C (nodal_bounded_atoms x n i hA low _ (by change |(0:ℤ)|≤A;simp;omega))
  have valP:=unroll_bound hA P (local_bounded_atoms x n i hA low _) (n i) len (-x i) (by rw [abs_neg];exact low i)
  have valD:=scalar_zero_bound hA D (power_bounded hA _ (den_bounded_atoms x n i hA low) _)
  have outer:(2:ℤ)^heightExponent Q H b=A^(2*rowSize Q H+H+1):=pow_mul ..
  rw [outer]
  constructor
  · change |C.scalar 0*horner (get (P.dense (n i))) (-x i) (n i) 0|≤_
    rw [abs_mul,horner_spec];simp only [zero_add]
    have prod:=mul_le_mul valC valP (abs_nonneg _) (pow_nonneg (by omega:0≤A) _)
    apply prod.trans;rw [←pow_add]
    apply pow_le_pow_right₀ hAb
    change (nodalExpr x n i (.value 0)).nodes+((localExpr x n i j.val).nodes+n i+1)≤_
    have u:=bounded i;omega
  · have same:D.scalar 0=(emit x n i j.val).2:=by
      change ((denExpr x n i).power (n i+1)).scalar 0=((denExpr x n i).scalar 0)^(n i+1)
      rw [scalar_spec,poly_power,eval_pow,scalar_spec]
    rw [←same]
    exact valD.trans (pow_le_pow_right₀ hAb (show D.nodes≤_ by change ((denExpr x n i).power (n i+1)).nodes≤_;omega))

theorem signed {I:Type} (j:Fin (n i)) (u:I→Bool) :
    let W:=outputWidth Q H b
    let y:=(HermiteWord.pair x n i W j.val).run u
    ((bitWord (y ∘ Sum.inl)).toInt,(bitWord (y ∘ Sum.inr)).toInt)=emit x n i j.val := by
  dsimp only
  rw [HermiteWord.pair_run]
  change ((bitWord (enc _ _)).toInt,(bitWord (enc _ _)).toInt)=_
  simp only [enc,bitWord_bits]
  let exp:=heightExponent Q H b
  have space:2^(outputWidth Q H b-1)=(2:ℤ)^exp*2:=by change 2^(exp+2-1)=_;rw [show exp+2-1=exp+1 by omega,pow_succ]
  have mag:=magnitude x n i bounded b bitsIn j
  have room (v:ℤ) (hv:|v|≤2^exp) : (BitVec.ofInt (outputWidth Q H b) v).toInt=v := by
    apply BitVec.toInt_ofInt_eq_self (by unfold outputWidth;omega)
    · rw [space]
      have h:0<(2:ℤ)^exp:=by positivity
      have := abs_le.mp hv
      omega
    · rw [space]
      have h:0<(2:ℤ)^exp:=by positivity
      have := abs_le.mp hv
      omega
  rw [room _ mag.1,room _ mag.2]

#print axioms magnitude
#print axioms signed

end Paper7.HermiteEmitter
