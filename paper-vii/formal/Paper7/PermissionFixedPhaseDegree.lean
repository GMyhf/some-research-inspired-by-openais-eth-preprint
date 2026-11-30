import Paper7.PermissionFixedPhaseCloning

/-! Every phase has exactly one incoming and one outgoing implication.
Each chronological literal contributes at most one more occurrence. -/
namespace Paper7.PermissionFixedPhaseDegree
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionFixedPhaseCloning
open NormalBarrier.CircuitOrdinary Finset
open scoped Classical BigOperators
def mark {P:Type} [DecidableEq P] (z t:P):ℕ:=if t=z then 1 else 0
theorem onelink (n h:ℕ) (z:sites n h):occurrences (links n h) z=2:=by
  let e:=Equiv.prodCongr (Equiv.refl (Fin n)) (finRotate (h+1))
  have a:(∑i:Fin (n*(h+1)),mark z (finProdFinEquiv.symm i))=1:=by
    rw [Equiv.sum_comp];simp [mark]
  have b:(∑i:Fin (n*(h+1)),mark z (next (finProdFinEquiv.symm i)))=1:=by
    change (∑i,mark z ((finProdFinEquiv.symm.trans e) i))=1;rw [Equiv.sum_comp];simp [mark]
  simp only [links,occurrences,List.countP_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    PermissionOrderedClonePaths.link,List.countP_cons,List.countP_nil,zero_add,decide_eq_true_eq,sum_add_distrib]
  change (∑i,mark z (next (finProdFinEquiv.symm i)))+(∑i,mark z (finProdFinEquiv.symm i))=2
  rw [a,b]
variable {n:ℕ} (F:CNF (Fin n))
theorem source_occ (z:sites n (total F)):occurrences (copies F) z≤1:=by
  have unique:Function.Injective (site F):=by
    intro a b eq;exact (numbering F).injective (Fin.succ_injective _ (congrArg Prod.snd eq))
  have bound:(∑p:Position F,if site F p=z then 1 else 0)≤1:=by
    by_cases hit:∃p,site F p=z
    · obtain ⟨p,rfl⟩:=hit;simp [unique.eq_iff]
    · have nz (p:Position F):site F p≠z:=fun k=>hit ⟨p,k⟩
      simp only [nz,if_false,sum_const_zero,Nat.zero_le]
  simp only [occurrences,copies,List.countP_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  simp_rw [count_fn];simp only [decide_eq_true_eq];simpa only [Fintype.sum_sigma] using bound
theorem numeric_degree (i:Fin (n*(total F+1))):2≤occurrences (formula F) i ∧ occurrences (formula F) i≤3:=by
  let z:sites n (total F):=finProdFinEquiv.symm i
  have moved:occurrences (formula F) i=occurrences (core F) z:=by
    change ((rename spot (core F)).flatten.countP _)=(core F).flatten.countP _
    rw [rename,←List.map_flatten];simp only [List.countP_map]
    apply List.countP_congr;intro a _;change (decide (spot a.1=i)=true) ↔ decide (a.1=z)=true
    simp only [decide_eq_true_eq];exact finProdFinEquiv.apply_eq_iff_eq_symm_apply
  rw [moved,core,occurrences_append,onelink];have h:=source_occ F z;omega
theorem used:Function.Surjective (owner (formula F)):=by
  intro z
  obtain ⟨p⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card (Fiber (formula F) z) from
    (occurrences_card (formula F) z ▸ (show 0<occurrences (formula F) z from (by have:=numeric_degree F z;omega))))
  exact ⟨p.val,p.property⟩
theorem three (h:∀C∈F,C.length≤3):∀C∈formula F,C.length≤3:=by
  intro C mem;obtain ⟨D,hd,rfl⟩:=List.mem_map.mp mem
  rw [List.length_map];rcases List.mem_append.mp hd with old|cyc
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp old;simpa using h F[j] (List.getElem_mem ..)
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp cyc;exact (by decide:2≤3)
#print axioms numeric_degree
#print axioms used
end Paper7.PermissionFixedPhaseDegree
