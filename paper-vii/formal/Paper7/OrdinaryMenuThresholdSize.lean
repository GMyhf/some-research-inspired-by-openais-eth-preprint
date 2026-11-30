import Paper7.OrdinaryMenuThresholdHost

/-! The appended threshold units occupy distinct original-input root copies.
All signs have the same literal incidence pattern. The complete bounded-degree
clause file and its variable set have linear size in the number of threshold bits. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold
open DefinitionalCNF
open scoped Classical BigOperators
variable {n:ℕ}
theorem spot_injective:Function.Injective (spot n):=by
  intro i j eq_
  have step:port n i=port n j:=(CNFCloning.root_unique (source n) _ _).mp eq_
  exact Sum.inr.inj (Sum.inl.inj step)

theorem uses (b:Fin n→Bool) (v:CNFCloning.Clone (source n)):
    CNFCloning.occurrences (pin b) v=∑i:Fin n,if spot n i=v then 1 else 0:=by
  simp only [CNFCloning.occurrences,pin,List.countP_flatten,List.map_ofFn,Fin.sum_ofFn,
    Function.comp_apply,List.countP_cons,List.countP_nil,zero_add,decide_eq_true_eq]

theorem degree (b:Fin n→Bool) (v:CNFCloning.Clone (source n)):CNFCloning.occurrences (formula b) v≤3:=by
  rw [formula,CNFCloning.occurrences_append,uses]
  by_cases old:∃i,spot n i=v
  · obtain ⟨j,rfl⟩:=old
    simp only [spot_injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact (CNFCloning.marked_root_occurrences _ _).le
  · have empty (i:Fin n):spot n i≠v:=fun e=>old ⟨_,e⟩
    simp only [if_neg (empty _),Finset.sum_const_zero,add_zero]
    exact CNFCloning.occurrence_three _ _

theorem width (b:Fin n→Bool) (c:Clause (CNFCloning.Clone (source n))) (hc:c∈formula b):c.length≤3:=by
  rcases List.mem_append.mp hc with h|h
  · exact CNFCloning.encode_width _ (output_size (gate n).body (gate n).output).2 c h
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;simp

private theorem amounts {V:Type} (F:CNF V) (small:∀c∈F,c.length≤3):(F.map List.length).sum≤3*F.length:=by
  induction F with
  | nil=>simp
  | cons c cs ih=>
    have one:=small c List.mem_cons_self
    have rest:=ih (fun v h=>small v (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons];omega

theorem linear_size (b:Fin n→Bool):n≤(formula b).length ∧
    (formula b).length+Fintype.card (CNFCloning.Clone (source n))≤550*(n+1):=by
  have cap:=(output_size (gate n).body (gate n).output).1
  change (source n).length≤3*(gate n).length+1 at cap
  have vars:Fintype.card (Vars n)=2*n+(gate n).length:=by simp [Vars,Input];omega
  have widths:=amounts (source n) (output_size (gate n).body (gate n).output).2
  rw [formula,List.length_append,pin,List.length_ofFn,CNFCloning.encode_size,CNFCloning.clone_card,vars,gates] at *
  omega

theorem incidence (b c:Fin n→Bool):((formula b).map (List.map Prod.fst))=((formula c).map (List.map Prod.fst)):=by
  simp [formula,pin,List.map_ofFn,Function.comp_def]

end Paper7.OrdinaryMenuThreshold
#print axioms Paper7.OrdinaryMenuThreshold.degree
#print axioms Paper7.OrdinaryMenuThreshold.linear_size
#print axioms Paper7.OrdinaryMenuThreshold.incidence
