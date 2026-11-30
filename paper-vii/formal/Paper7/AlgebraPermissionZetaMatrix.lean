import Paper7.AlgebraPermissionBalancedCut
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The actual subset zeta and signed Möbius matrices on independent
arc bits are mutually inverse over any commutative ring, including
rings with nilpotents. -/
namespace Paper7.PermissionZetaMatrix
open Finset
open scoped Classical
variable {I R:Type} [Fintype I] [CommRing R]
abbrev Bits (I:Type):=I→Bool
def coordinates (D:Matrix Bool Bool R):Matrix (Bits I) (Bits I) R:=fun x y=>∏i,D (x i) (y i)
def lower:Matrix Bool Bool R:=fun a x=>if x=true ∧ a=false then 0 else 1
def signed:Matrix Bool Bool R:=fun a x=>if x=true ∧ a=false then 0 else if a=true ∧ x=false then -1 else 1
def Z (I:Type)[Fintype I](R:Type)[CommRing R]:Matrix (Bits I) (Bits I) R:=coordinates lower
def U (I:Type)[Fintype I](R:Type)[CommRing R]:Matrix (Bits I) (Bits I) R:=coordinates signed
def Sub (x a:Bits I):Prop:=∀i,x i=true→a i=true
instance (x a:Bits I):Decidable (Sub x a):=inferInstanceAs (Decidable (∀i,x i=true→a i=true))
def gap (a x:Bits I):ℕ:=(univ.filter (fun i=>a i=true ∧ x i=false)).card

theorem entries (a x:Bits I):Z I R a x=(if Sub x a then 1 else 0) ∧
    U I R a x=(if Sub x a then (-1:R)^(gap a x) else 0):=by
  by_cases yes:Sub x a
  · have no (i:I):¬(x i=true ∧ a i=false):=fun h=>Bool.noConfusion ((yes i h.1).symm.trans h.2)
    simp [Z,U,coordinates,lower,signed,yes,no,prod_ite,gap]
  · have bad:∃i,x i=true ∧ a i=false:=by
      by_contra! none_;exact yes (fun i hi=>Bool.eq_true_of_not_eq_false (none_ i hi))
    obtain ⟨i,xi,ai⟩:=bad
    simp only [if_neg yes]
    exact ⟨prod_eq_zero (mem_univ i) (by simp [lower,xi,ai]),prod_eq_zero (mem_univ i) (by simp [signed,xi,ai])⟩

variable [DecidableEq I]
theorem tensor_mul (P Q:Matrix Bool Bool R):coordinates (I:=I) (P*Q)=coordinates P*coordinates Q:=by
  ext a x;simp only [coordinates,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

omit [DecidableEq I] in
theorem tensor_one:coordinates (I:=I) (1:Matrix Bool Bool R)=1:=by
  ext a x;by_cases eq:a=x
  · subst x;simp [coordinates]
  · obtain ⟨i,ne⟩:=Function.ne_iff.mp eq
    rw [Matrix.one_apply_ne eq];exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne ne)

theorem local_inverses:(lower (R:=R))*signed=1 ∧ (signed (R:=R))*lower=1:=by
  have all:(univ:Finset Bool)={false,true}:=by decide
  constructor <;> ext x y <;> cases x <;> cases y <;> simp [Matrix.mul_apply,all,lower,signed]

theorem inverses:Z I R*U I R=1 ∧ U I R*Z I R=1:=by
  unfold Z U
  exact ⟨(tensor_mul ..).symm.trans ((congrArg coordinates local_inverses.1).trans tensor_one),
    (tensor_mul ..).symm.trans ((congrArg coordinates local_inverses.2).trans tensor_one)⟩

noncomputable def unit (I:Type)[Fintype I][DecidableEq I](R:Type)[CommRing R]:(Matrix (Bits I) (Bits I) R)ˣ:=
  ⟨Z I R,U I R,inverses.1,inverses.2⟩

#print axioms entries
#print axioms inverses
end Paper7.PermissionZetaMatrix
