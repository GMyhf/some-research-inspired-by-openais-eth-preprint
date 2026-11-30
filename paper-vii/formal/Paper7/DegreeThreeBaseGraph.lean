import Paper7.DegreeThreeBaseLocalOrder
import Paper7.DegreeThreeTour

/-! The initial named-edge graph consists of one fixed spanning ring
and one alternative incident edge at each variable/clause vertex. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv
open scoped Classical

def altSource:Fin 6→Fin 12:=![0,7,2,9,4,11]
def altTarget:Fin 6→Fin 12:=![1,6,8,3,10,5]
abbrev Extra (n m:ℕ):=Fin n⊕(Fin m×Fin 6)
abbrev Edge (n m:ℕ):=Vertex n m⊕Extra n m

def extraSource {n m:ℕ}:Extra n m→Vertex n m
  | .inl v=>variable_ v 0
  | .inr (c,i)=>clause c (altSource i)
def extraTarget {n m:ℕ}:Extra n m→Vertex n m
  | .inl v=>variable_ v 1
  | .inr (c,i)=>clause c (altTarget i)

def graph (n m:ℕ):Graph (Vertex n m) (Edge n m) where
  src:=Sum.elim id extraSource
  dst:=Sum.elim (next (fun _=>0)) extraTarget

def alternative (j:Fin 3):Fin 12→Option (Fin 6):=match j.val with
  | 0=>fun _=>none
  | 1=>![some 0,none,some 2,none,none,none,none,some 1,none,some 3,none,none]
  | _=>![some 0,none,none,none,some 4,none,none,some 1,none,none,none,some 5]

theorem table_kept:∀j i,alternative j i=none→clauseNext 0 i=clauseNext j i:=by decide
theorem table_source:∀j i k,alternative j i=some k→altSource k=i:=by decide
theorem table_target:∀j i k,alternative j i=some k→altTarget k=clauseNext j i:=by decide
theorem table_last:∀j,alternative j 5=none:=by decide

variable {n m:ℕ}

def chooseClause (c:Fin m) (j:Fin 3) (i:Fin 12):Edge n m:=
  (alternative j i).elim (.inl (clause c i)) (fun k=>.inr (.inr (c,k)))

theorem choose_source (c:Fin m) (j:Fin 3) (i:Fin 12):
    (graph n m).src (chooseClause c j i)=clause c i:=by
  unfold chooseClause
  cases eq:alternative j i with
  | none=>rfl
  | some k=>
    change clause c (altSource k)=clause c i
    rw [table_source j i k eq]

theorem choose_target (c:Fin m) (j:Fin 3) (i:Fin 12) (not_last:i≠5):
    (graph n m).dst (chooseClause c j i)=clause c (clauseNext j i):=by
  unfold chooseClause
  cases eq:alternative j i with
  | none=>
    change next (fun _=>0) (clause c i)=clause c (clauseNext j i)
    rw [clause_at _ c i not_last,table_kept j i eq]
  | some k=>
    change clause c (altTarget k)=clause c (clauseNext j i)
    rw [table_target j i k eq]

theorem choose_target_full (choice:Fin m→Fin 3) (c:Fin m) (i:Fin 12):
    (graph n m).dst (chooseClause c (choice c) i)=next choice (clause c i):=by
  by_cases last:i=5
  · subst i
    simp only [chooseClause,table_last,Option.elim_none]
    change next (fun _=>0) (clause c 5)=next choice (clause c 5)
    rw [clause_exit,clause_exit]
  · rw [choose_target c (choice c) i last,clause_at choice c i last]

def chosenEdge (x:Fin n→Bool) (choice:Fin m→Fin 3):Vertex n m→Edge n m
  | .inl (v,i)=>if i=0 then if x v then .inr (.inl v) else .inl (variable_ v i) else .inl (variable_ v i)
  | .inr (.inl (c,i))=>chooseClause c (choice c) i
  | .inr (.inr i)=>.inl (connector i)

theorem chosen_source (x:Fin n→Bool) (choice:Fin m→Fin 3) (v:Vertex n m):
    (graph n m).src (chosenEdge x choice v)=v:=by
  rcases v with ⟨v,i⟩| (⟨c,i⟩|i)
  · fin_cases i
    · cases eq:x v <;>simp [chosenEdge,eq,graph,extraSource,variable_]
    · rfl
  · exact choose_source c (choice c) i
  · rfl

theorem chosen_target (x:Fin n→Bool) (choice:Fin m→Fin 3) (v:Vertex n m):
    (graph n m).dst (chosenEdge x choice v)=next choice v:=by
  rcases v with ⟨v,i⟩| (⟨c,i⟩|i)
  · fin_cases i
    · change (graph n m).dst (chosenEdge x choice (variable_ v 0))=next choice (variable_ v 0)
      rw [variable_next]
      cases eq:x v
      · simpa only [chosenEdge,variable_,if_pos rfl,eq,Bool.false_eq_true,if_false,graph,Sum.elim_inl,id_eq] using (variable_next (n:=n) (m:=m) (fun _=>0) v)
      · simp [chosenEdge,variable_,eq,graph,extraTarget]
    · change next (fun _=>0) (variable_ v 1)=next choice (variable_ v 1)
      rw [variable_exit,variable_exit]
  · exact choose_target_full choice c i
  · fin_cases i
    · exact (connector_next (n:=n) (fun _=>0) (0:Fin 2)).trans (connector_next choice (0:Fin 2)).symm
    · exact (connector_next (n:=n) (fun _=>0) (1:Fin 2)).trans (connector_next choice (1:Fin 2)).symm
    · exact (connector_last (n:=n) (fun _=>0)).trans (connector_last choice).symm

def generate (x:Fin n→Bool) (choice:Fin m→Fin 3):(graph n m).Tour where
  next:=next choice
  edge:=chosenEdge x choice
  source:=chosen_source x choice
  target:=chosen_target x choice
  spanning:=spanning choice

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.generate
