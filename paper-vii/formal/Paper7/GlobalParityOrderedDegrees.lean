import Paper7.GlobalParitySecondTargets
import Paper7.NormalBarrierCircuitDegree

/-! The compact second clone has one literal from the genuine old
position and at most two incident links. The proof counts every actual
row of the chosen chronological order. -/
noncomputable section
namespace Paper7.GlobalParityOrderedDegrees
open DefinitionalCNF CNFCloning OccurrenceCycle GlobalParityChronologicalNames
open GlobalParityOrderedOccurrence GlobalParityOrderedPermissions OrdinaryPermissions
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
def graph_:=GlobalParityOrderedOccurrence.formula F (secondOrder F) (GlobalParitySecondTargets.signs F)
theorem once (v:Copy F):occurrences (GlobalParityOrderedOccurrence.body F (secondOrder F) (GlobalParitySecondTargets.signs F)) v=1:=by
  simp only [occurrences,GlobalParityOrderedOccurrence.body,List.countP_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  simp_rw [count_list];simp only [decide_eq_true_eq]
  change (∑i,∑j,if second_ F ⟨i,j⟩=v then 1 else 0)=1
  rw [←Fintype.sum_sigma (fun x:Position F=>if second_ F x=v then (1:ℕ) else 0),←(second_ F).symm.sum_comp];simp
theorem sums {I A:Type} [Fintype I] (ord:I≃Fin l) (v:A) [DecidableEq A] (f:I→CNF A):
    occurrences (flatten_ ord f) v=∑i,occurrences (f i) v:=by
  have flat (L:List (CNF A)):occurrences L.flatten v=(L.map (fun a=>occurrences a v)).sum:=by
    induction L with | nil=>rfl | cons x L ih=>rw [List.flatten_cons,occurrences_append,ih,List.map_cons,List.sum_cons]
  rw [flatten_,flat,List.map_ofFn,List.sum_ofFn]
  exact Equiv.sum_comp ord.symm (fun i=>occurrences (f i) v)
theorem degree (v:Copy F):0<occurrences (graph_ F) v ∧ occurrences (graph_ F) v≤3:=by
  have one:occurrences (OccurrenceCycle.source F) v=1:=by convert source_once F v using 1;exact congrArg (fun dec:DecidableEq (Copy F)=>@occurrences _ dec (OccurrenceCycle.source F) v) (Subsingleton.elim _ _)
  have small:occurrences (cloned F) v≤3:=by convert degree_three F v using 1;exact congrArg (fun dec:DecidableEq (Copy F)=>@occurrences _ dec (cloned F) v) (Subsingleton.elim _ _)
  have eq:occurrences (graph_ F) v=occurrences (cloned F) v:=by
    rw [graph_,GlobalParityOrderedOccurrence.formula,occurrences_append,once,links,sums,cloned,occurrences_append,one,
      OccurrenceCycle.implications,enumerate_sum (fun S=>occurrences S v) rfl (fun _ _=>occurrences_append ..)]
  have lower:0<occurrences (graph_ F) v:=by rw [graph_,GlobalParityOrderedOccurrence.formula,occurrences_append,once];omega
  exact ⟨lower,eq.trans_le small⟩
theorem width_ (h:∀c∈F,c.length≤3):∀c∈graph_ F,c.length≤3:=by
  intro c hc;rcases List.mem_append.mp hc with old|new
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp old
    exact (List.length_ofFn ..).le.trans (h _ (List.getElem_mem _))
  · obtain ⟨t,ht,hc⟩:=List.mem_flatten.mp new
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht
    unfold block at hc;split at hc <;>simp_all
theorem used:Function.Surjective (owner (graph_ F)):=by
  intro v;have more:0<Fintype.card (Fiber (graph_ F) v):=by
    rw [NormalBarrier.CircuitOrdinary.occurrences_card];exact (degree F v).1
  obtain ⟨x⟩:=Fintype.card_pos_iff.mp more;exact ⟨x.val,x.property⟩
#print axioms degree
#print axioms width_
#print axioms used
end Paper7.GlobalParityOrderedDegrees
end

