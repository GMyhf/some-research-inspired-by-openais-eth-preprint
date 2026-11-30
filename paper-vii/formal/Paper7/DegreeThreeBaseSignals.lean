import Paper7.DegreeThreeBaseGraph

/-! Actual signal edges read exactly the variable truth values and
the three right-hand clause arcs. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv
open scoped Classical
variable {n m:ℕ}

def variableSignal (v:Fin n):Edge n m:=.inr (.inl v)
def directPosition:Fin 3→Fin 12:=![0,2,4]
def clauseSignal (c:Fin m) (j:Fin 3):Edge n m:=match j.val with
  | 0=>.inr (.inr (c,0))
  | 1=>.inl (clause c 2)
  | _=>.inl (clause c 4)

theorem variable_signal (x:Fin n→Bool) (choice:Fin m→Fin 3) (v:Fin n):
    (generate x choice).Uses (variableSignal v) ↔ x v=true:=by
  cases h:x v <;>
    simp [Graph.Tour.Uses,generate,variableSignal,graph,extraSource,chosenEdge,variable_,h]

theorem clause_signal_source (c:Fin m) (j:Fin 3):
    (graph n m).src (clauseSignal c j)=clause c (directPosition j):=by
  fin_cases j <;>rfl

theorem table_signal (c:Fin m) (k j:Fin 3):
    chooseClause (n:=n) c k (directPosition j)=clauseSignal c j ↔ k≠j:=by
  fin_cases k <;>fin_cases j <;>
    simp [chooseClause,alternative,directPosition,clauseSignal,clause]

theorem clause_signal (x:Fin n→Bool) (choice:Fin m→Fin 3) (c:Fin m) (j:Fin 3):
    (generate x choice).Uses (clauseSignal c j) ↔ choice c≠j:=by
  change chosenEdge x choice ((graph n m).src (clauseSignal c j))=clauseSignal c j ↔ _
  rw [clause_signal_source]
  exact table_signal c (choice c) j

theorem generate_injective:
    Function.Injective (fun z:(Fin n→Bool)×(Fin m→Fin 3)=>generate z.1 z.2):=by
  rintro ⟨x,choice⟩ ⟨y,other⟩ eq
  change generate x choice=generate y other at eq
  apply Prod.ext
  · funext v
    apply Bool.eq_iff_iff.mpr
    have same:(generate x choice).Uses (variableSignal v) ↔
        (generate y other).Uses (variableSignal v):=by rw [eq]
    exact (variable_signal x choice v).symm.trans (same.trans (variable_signal y other v))
  · funext c
    by_contra ne
    have used:(generate x choice).Uses (clauseSignal c (other c)):=
      (clause_signal x choice c (other c)).mpr ne
    rw [eq] at used
    exact (clause_signal y other c (other c)).mp used rfl

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.generate_injective
