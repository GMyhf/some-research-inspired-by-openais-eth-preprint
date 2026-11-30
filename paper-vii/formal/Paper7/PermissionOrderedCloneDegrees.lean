import Paper7.PermissionOrderedCloneFormula
import Paper7.PermissionOrderedCloneBalance
import Paper7.NormalBarrierCircuitDegree

/-! Every named site occurs twice in the chronological implication
chains. Each actual source leaf has just one further literal. -/
namespace Paper7.PermissionOrderedCloneDegrees
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionOrderedClonePaths PermissionOrderedCloneFormula
open Finset NormalBarrier.CircuitOrdinary
open scoped Classical BigOperators
def mark (z t:Site n h):ℕ:=if t=z then 1 else 0
theorem block (a b:Fin l→Site n h) (z:Site n h):
    occurrences (List.ofFn (fun i=>link (a i) (b i))) z=(∑i,mark z (a i))+(∑i,mark z (b i)):=by
  simp only [occurrences,List.countP_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    link,List.countP_cons,List.countP_nil,zero_add,decide_eq_true_eq,mark,Finset.sum_add_distrib]
  omega
theorem partition (z:Site n h):(∑v:Fin n,mark z (root_ v))+(∑v:Fin n,mark z (anchor v))+(∑i:Fin h,mark z (leaf i))=1:=by
  rcases z with v|v|i <;> simp [mark,root_,anchor,leaf]
theorem links (o:Fin h→Fin n) (z:Site n h):occurrences (cycles o) z=2:=by
  rw [cycles,occurrences_append,occurrences_append,starts,moves,closes,block,block,block]
  have b:=PermissionOrderedCloneBalance.whole o (mark z);have p:=partition z;omega
variable {n:ℕ} (F:CNF (Fin n))
theorem source_ (z:Site n (total F)):occurrences (copies F) z≤1:=by
  let p:Position F→Site n (total F):=fun x=>leaf (numbering F x)
  have emb:Function.Injective p:=by intro u v e;exact (numbering F).injective (Sum.inr.inj (Sum.inr.inj e))
  have bound:(∑x:Position F,if p x=z then 1 else 0)≤1:=by
    by_cases hit:∃u,p u=z
    · obtain ⟨u,rfl⟩:=hit;simp [emb.eq_iff]
    · have nz (u:Position F):p u≠z:=fun e=>hit ⟨u,e⟩
      simp only [nz,if_false,sum_const_zero,Nat.zero_le]
  simp only [occurrences,copies,List.countP_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  simp_rw [count_fn];simp only [decide_eq_true_eq]
  simpa only [Fintype.sum_sigma] using bound
theorem core_occ (z:Site n (total F)):2≤occurrences (core F) z ∧ occurrences (core F) z≤3:=by
  rw [core,occurrences_append,links];have bound:=source_ F z;omega
theorem named_degree (x:Fin (n+(n+total F))):
    2≤occurrences (formula F) x ∧ occurrences (formula F) x≤3:=by
  let e:=order n (total F);let u:=e.symm x
  have eq:occurrences (formula F) x=occurrences (core F) u:=by
    change ((rename e (core F)).flatten.countP _)=(core F).flatten.countP _
    rw [rename,←List.map_flatten];simp only [List.countP_map]
    apply List.countP_congr;intro a _
    change (decide (e a.1=x)=true) ↔ decide (a.1=u)=true
    simp only [decide_eq_true_eq]
    exact e.apply_eq_iff_eq_symm_apply
  rw [eq];exact core_occ F u
theorem used:Function.Surjective (owner (formula F)):=by
  intro x;have h:0<Fintype.card (Fiber (formula F) x):=by
    rw [occurrences_card];exact lt_of_lt_of_le (by decide:0<2) (named_degree F x).1
  obtain ⟨y⟩:=Fintype.card_pos_iff.mp h
  exact ⟨y.val,y.property⟩

#print axioms named_degree
#print axioms used
end Paper7.PermissionOrderedCloneDegrees
