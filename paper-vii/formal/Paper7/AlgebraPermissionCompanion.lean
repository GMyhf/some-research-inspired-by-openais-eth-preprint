import Paper7.AlgebraPermissionCoordinateJet
import Mathlib.Algebra.Polynomial.Monic

/-! Compute the multiplication constants of an actual power basis
from the coefficients of its monic defining polynomial. Multiplication
by the generator shifts the vector and reduces only its highest term. -/
namespace Paper7.PermissionCompanion
open Finset Polynomial
open scoped Polynomial BigOperators
variable {R S:Type} [CommRing R] [CommRing S] {n:ℕ}
def shift (v:Fin (n+1)→R):Fin (n+1)→R:=Fin.cases 0 (fun i=>v i.castSucc)
def move (c v:Fin (n+1)→R) (i:Fin (n+1)):R:=shift v i-v (Fin.last n)*c i
def first (i:Fin (n+1)):R:=if i=0 then 1 else 0
def power (c:Fin (n+1)→R):ℕ→Fin (n+1)→R
  | 0=>first
  | j+1=>move c (power c j)
noncomputable def poly (v:Fin (n+1)→R):R[X]:=∑i:Fin (n+1),C (v i)*X^i.val
noncomputable def modulus (c:Fin (n+1)→R):R[X]:=X^(n+1)+poly c

theorem shift_identity (v:Fin (n+1)→R):
    X*poly v=poly (shift v)+C (v (Fin.last n))*X^(n+1):=by
  unfold poly
  rw [Fin.sum_univ_castSucc (fun i:Fin (n+1)=>C (v i)*X^i.val),Fin.sum_univ_succ (fun i:Fin (n+1)=>C (shift v i)*X^i.val)]
  simp only [shift,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,Fin.coe_castSucc,Fin.val_last,map_zero,
    zero_mul,zero_add,mul_add,Finset.mul_sum]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl;intro i _;rw [pow_succ];ring
  · rw [pow_succ];ring

theorem reduction (c v:Fin (n+1)→R):poly (move c v)=X*poly v-C (v (Fin.last n))*modulus c:=by
  have transformed:poly (move c v)=poly (shift v)-C (v (Fin.last n))*poly c:=by
    unfold poly;simp only [move,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  rw [transformed,shift_identity];unfold modulus;ring

theorem maps (φ:R→+*S) (c:Fin (n+1)→R) (r:ℕ) (i:Fin (n+1)):φ (power c r i)=power (φ∘c) r i:=by
  induction r generalizing i with
  | zero=>simp [power,first]
  | succ r ih=>
    simp only [power,move,map_sub,map_mul,ih,Function.comp_apply]
    apply congrArg (fun a=>a-_)
    refine Fin.cases ?_ (fun j=>?_) i
    · exact map_zero φ
    · exact ih _

theorem first_poly:poly (first (R:=R) (n:=n))=1:=by
  classical
  unfold poly first;rw [sum_eq_single 0]
  · simp
  · intro i _ h;simp [h]
  · simp

variable [Algebra R S]
theorem powers (c:Fin (n+1)→R) (a:S) (relation:aeval a (modulus c)=0) (j:ℕ):
    aeval a (poly (power c j))=a^j:=by
  induction j with
  | zero=>simp [power,first_poly]
  | succ j ih=>rw [power,reduction,map_sub,map_mul,aeval_X,map_mul,relation,mul_zero,sub_zero,ih,pow_succ']

theorem constants (c:Fin (n+1)→R) (a:S) (B:Module.Basis (Fin (n+1)) R S)
    (basis_:∀i,B i=a^i.val) (relation:aeval a (modulus c)=0) (i j k:Fin (n+1)):
    B.repr (B i*B j) k=power c (i.val+j.val) k:=by
  have e:=(powers c a relation (i.val+j.val)).symm
  rw [basis_,basis_,←pow_add,e]
  simp only [poly,map_sum,map_mul,map_pow,aeval_X,aeval_C]
  simp_rw [←basis_,←Algebra.smul_def]
  simp only [map_smul,Module.Basis.repr_self,Finsupp.finset_sum_apply,Finsupp.smul_apply,Finsupp.single_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]

#print axioms reduction
#print axioms powers
#print axioms constants
end Paper7.PermissionCompanion
