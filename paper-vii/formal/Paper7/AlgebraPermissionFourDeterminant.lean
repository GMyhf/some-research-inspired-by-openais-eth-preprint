import Paper7.AlgebraPermissionFourTables
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Local integer matrices for a split four-switch can have off-diagonal
entry two. Their determinants and the determinants of the actual
positive-decision matrices and heterogeneous Kronecker products equal one. -/
namespace Paper7.PermissionFourDeterminant
open Finset PermissionFourTables
open scoped Matrix Kronecker

abbrev Colors:=Bool→Fin 3→Bool
def match_ (L:Colors)(x y h:Bool):Bool:=decide (∀j,owned (L h j) x y=h)
def number (L:Colors)(x y:Bool):ℕ:=(match_ L x y false).toNat+(match_ L x y true).toNat
def mono (L:Colors)(h c:Bool):ℕ:=(decide (∀j,L h j=c)).toNat
def sample (decision:Bool)(n:ℕ):ℕ:=if decision then (decide (0<n)).toNat else n

theorem off (L:Colors):number L false true=mono L false false+mono L true true ∧
    number L true false=mono L false true+mono L true false:=by decide +revert

theorem block:(∀(L:Colors)(d:Bool),(∀c,∃h j,L h j=c)→
    sample d (number L false false)*sample d (number L true true)=1 ∧
    sample d (number L false true)*sample d (number L true false)=0):=by decide

def local_ (d:Bool)(L:Colors):Matrix Bool Bool ℤ:=fun x y=>(sample d (number L x y):ℕ)

theorem det_bool (M:Matrix Bool Bool ℤ):
    M.det=M false false*M true true-M false true*M true false:=by
  have h:=Matrix.det_fin_two (Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm M)
  rw [Matrix.det_reindex_self] at h
  exact h

theorem det_one (d:Bool)(L:Colors)(mixed:∀c,∃h j,L h j=c):(local_ d L).det=1:=by
  rw [det_bool]
  obtain ⟨a,b⟩:=block L d mixed
  have left: local_ d L false false*local_ d L true true=1:=by unfold local_;exact_mod_cast a
  have right:local_ d L false true*local_ d L true false=0:=by unfold local_;exact_mod_cast b
  rw [left,right,sub_zero]

def tensor {R:Type*} [CommRing R] {n:ℕ}(M:Fin n→Matrix Bool Bool R):Matrix (Fin n→Bool) (Fin n→Bool) R:=
  fun x y=>∏i,M i (x i) (y i)

def split (n:ℕ):(Fin (n+1)→Bool) ≃ (Bool×(Fin n→Bool)) where
  toFun x:=(x 0,fun i=>x i.succ)
  invFun p:=Fin.cases p.1 p.2
  left_inv x:=funext (Fin.cases rfl (fun _=>rfl))
  right_inv p:=by ext <;> rfl

theorem det_tensor {R:Type*} [CommRing R] : ∀{n:ℕ}(M:Fin n→Matrix Bool Bool R),(∀i,(M i).det=1)→(tensor M).det=1:=by
  intro n;induction n with
  | zero=>intro M _
          have z:tensor M=1:=by ext x y;have eq:x=y:=Subsingleton.elim _ _;subst y;simp [tensor]
          rw [z,Matrix.det_one]
  | succ n ih=>
    intro M dets
    let L:=M 0;let rest:=fun i:Fin n=>M i.succ
    have perm:Matrix.reindex (split n) (split n) (tensor M)=L ⊗ₖ tensor rest:=by
      ext ⟨b,x⟩ ⟨c,y⟩
      change (∏i,M i (Fin.cases b x i) (Fin.cases c y i))=M 0 b c*∏i:Fin n,M i.succ (x i) (y i)
      rw [Fin.prod_univ_succ];rfl
    rw [←Matrix.det_reindex_self (split n) (tensor M),perm,Matrix.det_kronecker,ih rest (fun i=>dets i.succ),show L.det=1 from dets 0]
    simp

theorem full_rank {K:Type*} [Field K] {n:ℕ}(Z:Matrix (Fin n→Bool) (Fin n→Bool) ℤ)(unit_:Z.det=1):
    ((Int.castRingHom K).mapMatrix Z).rank=2^n:=by
  have det:((Int.castRingHom K).mapMatrix Z).det=1:=by rw [←RingHom.map_det,unit_,map_one]
  have u:=(Matrix.isUnit_iff_isUnit_det _).mpr (show IsUnit ((Int.castRingHom K).mapMatrix Z).det from det ▸ isUnit_one)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using Matrix.rank_of_isUnit _ u

#print axioms off
#print axioms det_one
#print axioms det_tensor
#print axioms full_rank
end Paper7.PermissionFourDeterminant
