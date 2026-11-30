import Paper7.AlgebraPermissionUniversalClause
import Paper7.AlgebraPermissionUniversalPath
import Mathlib.Logic.Equiv.Fin.Basic

/-! The three clauses in the fixed negative-one query are literal lists.
Each clause excludes exactly one ordered pair of spins. -/
namespace Paper7.PermissionClauseTransfer
open Finset DefinitionalCNF PermissionUniversalPath PermissionUniversalClause
open scoped Classical BigOperators

def forbidden (i:Fin 3):Bool×Bool:=![(false,false),(false,true),(true,false)] i
def row {V:Type} (i:Fin 3) (v w:V):Clause V:=[(v,!(forbidden i).1),(w,!(forbidden i).2)]
def binary (i:Fin 3):Matrix Bool Bool ℤ:=fun a b=>if (a,b)=forbidden i then 0 else 1
def transfer (i:Fin 3):Matrix Bool Bool ℤ:=binary i*mat^2

theorem clause_pair {V:Type} (i:Fin 3) (v w:V) (a b:Bool):
    (if ok (row i v w) ![a,b] then (1:ℤ) else 0)=binary i a b:=by
  fin_cases i <;> cases a <;> cases b <;> rfl

theorem actual {V:Type} (i:Fin 3) (v w:V) (z:V→Bool) (Q:Matrix Bool Bool ℤ):
    clause (row i v w) z Q=(Q*binary i*Q.transpose) (z v) (z w):=by
  unfold clause
  change (∑y:Fin 2→Bool,(if ok (row i v w) y then (1:ℤ) else 0)*∏j:Fin 2,Q (z (row i v w)[j].1) (y j))=_
  rw [←(finTwoArrowEquiv Bool).symm.sum_comp,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [sum_comm]
  apply sum_congr rfl;intro b _
  rw [sum_mul];apply sum_congr rfl;intro a _
  change (if ok (row i v w) ![a,b] then (1:ℤ) else 0)*(∏j:Fin 2,Q (z (row i v w)[j].1) (![a,b] j))=_
  rw [clause_pair,Fin.prod_univ_two];change binary i a b*(Q (z v) a*Q (z w) b)=_;ring

theorem symmetric:mat.transpose=mat:=by
  ext a b;cases a <;> cases b <;> rfl

def data (i:Fin 3):Matrix (Fin 2) (Fin 2) ℤ:=
  ![!![-12,5;17,-7],!![29,-12;17,-7],!![17,-7;-12,5]] i

def boolIndex (b:Bool):Fin 2:=if b then 1 else 0

theorem values (i:Fin 3) (a b:Bool):transfer i a b=data i (boolIndex a) (boolIndex b):=by
  obtain ⟨h0,h1,h2,h3⟩:=entries
  fin_cases i <;> cases a <;> cases b <;>
    norm_num [transfer,binary,forbidden,Matrix.mul_apply,pow_two,data,boolIndex,h0,h1,h2,h3]

theorem invariants (i:Fin 3): (data i).trace=(![-19,22,22]:Fin 3→ℤ) i ∧
    (data i).det=(![-1,1,1]:Fin 3→ℤ) i:=by
  fin_cases i <;> norm_num [data,Matrix.trace,Matrix.det_fin_two,Fin.sum_univ_two]

theorem tangent:(!![-5,36,12;10,-24,-14;34,34,-24]:Matrix (Fin 3) (Fin 3) ℤ).det=116:=by
  rw [Matrix.det_fin_three];decide

#print axioms actual
#print axioms values
#print axioms tangent
end Paper7.PermissionClauseTransfer
