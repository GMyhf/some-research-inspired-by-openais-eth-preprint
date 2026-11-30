import Paper7.CNFPortNetwork
import Paper7.CNFCloningOccurrences

namespace Paper7.CNFPortNetwork

open DefinitionalCNF CNFCloning PortPolynomial
open scoped BigOperators Classical

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def clausePorts (F : CNF V) (c : Fin F.length) :
    Port (clauseEnd F) c ≃ Fin F[c].length where
  toFun p := by
    rcases p with ⟨⟨d,j⟩,h⟩
    change d=c at h
    subst d
    exact j
  invFun j := ⟨⟨c,j⟩,rfl⟩
  left_inv p := by
    rcases p with ⟨⟨d,j⟩,h⟩
    change d=c at h
    subst d
    rfl
  right_inv _ := rfl

omit [Fintype V] [DecidableEq V] in
theorem clause_port_card (F : CNF V) (c : Fin F.length) :
    Fintype.card (Port (clauseEnd F) c)=F[c].length := by
  rw [Fintype.card_congr (clausePorts F c),Fintype.card_fin]

private theorem countP_ofFn {A : Type*} (p : A → Bool) (n : ℕ) (f : Fin n → A) :
    (List.ofFn f).countP p=∑ i, if p (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.countP_cons,ih,Fin.sum_univ_succ]
    omega

omit [Fintype V] in
theorem variable_port_card (F : CNF V) (v : V) :
    Fintype.card (Port (owner F) v)=occurrences F v := by
  rw [Fintype.card_subtype]
  have hc : (Finset.univ.filter (fun x : Position F => owner F x=v)).card=
      ∑ x : Position F,if owner F x=v then 1 else 0 := by
    simpa only [Nat.cast_id] using
      (Finset.sum_boole (R:=ℕ) (fun x : Position F => owner F x=v) Finset.univ).symm
  rw [hc]
  rw [Fintype.sum_sigma]
  unfold occurrences
  rw [List.countP_flatten]
  conv_rhs => rw [← List.ofFn_getElem_eq_map F
    (fun c : Clause V => c.countP (fun l => decide (l.1=v))),List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ j : Fin F[c].length,if owner F ⟨c,j⟩=v then 1 else 0)=
    (F[c]).countP (fun l => decide (l.1=v))
  conv_rhs => rw [← List.ofFn_getElem (F[c])]
  rw [countP_ofFn]
  simp only [decide_eq_true_eq,owner]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem wire_card (F : CNF V) :
    Fintype.card (Position F)=(F.map List.length).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map F List.length)

omit [Fintype V] in
theorem degree_three (F : CNF V) (hc : ∀ c∈F,c.length≤3)
    (hv : ∀ v,occurrences F v≤3) :
    (∀ v,Fintype.card (Port (owner F) v)≤3) ∧
    (∀ c,Fintype.card (Port (clauseEnd F) c)≤3) := by
  refine ⟨fun v => ?_,fun c => ?_⟩
  · rw [variable_port_card]; exact hv v
  · rw [clause_port_card]; exact hc F[c] (List.getElem_mem _)

#print axioms clause_port_card
#print axioms variable_port_card
#print axioms wire_card
#print axioms degree_three

end Paper7.CNFPortNetwork
