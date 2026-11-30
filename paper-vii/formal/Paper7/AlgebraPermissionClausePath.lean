import Paper7.AlgebraPermissionClauseTransfer
import Paper7.AlgebraPermissionUniversalChain

/-! An independently summed fresh variable at each letter composes the
actual signed binary clauses in their prescribed order. -/
namespace Paper7.PermissionClausePath
open Finset PermissionUniversalPath PermissionClauseTransfer
open scoped Classical BigOperators
abbrev M:=Matrix Bool Bool ℤ

def product (L:List (Fin 3)):M:=(L.map transfer).prod

def localRow (i:Fin 3):M:=mat*binary i*mat

def weight {n:ℕ} (l:Fin n→Fin 3) (a:Bool) (s:Fin n→Bool) (y:Bool):ℤ:=
  (∏j:Fin n,localRow (l j) (Fin.cons (α:=fun _=>Bool) a s j.castSucc) (s j))*
    mat (Fin.cons (α:=fun _=>Bool) a s (Fin.last n)) y

theorem head (l:Fin (n+1)→Fin 3) (a b:Bool) (s:Fin n→Bool) (y:Bool):
    weight l a (Fin.cons b s) y=localRow (l 0) a b*weight (Fin.tail l) b s y:=by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.castSucc_succ,Fin.cons_succ,Fin.tail]
  rw [mul_assoc];rfl

theorem contract {n:ℕ} (l:Fin n→Fin 3) (a y:Bool):
    (∑s:Fin n→Bool,weight l a s y)=(mat*product (List.ofFn l)) a y:=by
  induction n generalizing a with
  | zero=>simp [product,weight]
  | succ n ih=>
    rw [←(Fin.consEquiv (fun _:Fin (n+1)=>Bool)).sum_comp,Fintype.sum_prod_type,List.ofFn_succ]
    change (∑b,∑s:Fin n→Bool,weight l a (Fin.cons b s) y)=_
    simp_rw [head,←mul_sum,ih]
    change (localRow (l 0)*(mat*product (List.ofFn (Fin.tail l)))) a y=_
    simp [product,localRow,transfer,pow_two,mul_assoc];rfl

def letters (k₀ k₁ k₂:ℕ):List (Fin 3):=
  List.replicate (2*k₀) 0++List.replicate (2*k₁) 1++List.replicate (2*k₂) 2

theorem grid (k₀ k₁ k₂:ℕ):
    mat*product (letters k₀ k₁ k₂)=mat*transfer 0^(2*k₀)*transfer 1^(2*k₁)*transfer 2^(2*k₂):=by
  simp [product,letters,mul_assoc]

theorem length (a b c:Fin (h+1)):(letters a.val b.val c.val).length≤6*h:=by
  simp [letters];have:=a.isLt;have:=b.isLt;have:=c.isLt;omega

#print axioms contract
#print axioms grid
end Paper7.PermissionClausePath
