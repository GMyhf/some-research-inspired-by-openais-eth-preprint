import Paper7.CNFCloning

namespace Paper7.CNFCloning

open DefinitionalCNF
open scoped BigOperators

private theorem countP_ofFn {A : Type*} (p : A → Bool) (n : ℕ) (f : Fin n → A) :
    (List.ofFn f).countP p=∑ i, if p (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.countP_cons,ih,Fin.sum_univ_succ]
    omega

private theorem indicator_injective {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (b : B) :
    (∑ a, if f a=b then 1 else 0)≤1 := by
  classical
  by_cases h : ∃ a, f a=b
  · obtain ⟨a,rfl⟩ := h
    simp [hf.eq_iff]
  · have hz (a : A) : f a≠b := fun ha => h ⟨a,ha⟩
    simp [hz]

private theorem indicator_equiv {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A ≃ B) (b : B) : (∑ a, if f a=b then 1 else 0)=1 := by
  classical
  obtain ⟨a,rfl⟩ := f.surjective b
  simp [f.injective.eq_iff]

def occurrences {V : Type*} [DecidableEq V] (F : CNF V) (v : V) : ℕ :=
  F.flatten.countP (fun l => decide (l.1=v))

theorem occurrences_append {V : Type*} [DecidableEq V] (F G : CNF V) (v : V) :
    occurrences (F++G) v=occurrences F v+occurrences G v := by
  simp [occurrences,List.flatten_append]

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem source_occurrences (F : CNF V) (c : Clone F) : occurrences (source F) c≤1 := by
  classical
  simp only [occurrences,source,List.countP_flatten,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply]
  simp_rw [countP_ofFn]
  simp only [decide_eq_true_eq]
  simpa only [Fintype.sum_sigma] using indicator_injective (copy F) (copy_injective F) c

theorem cycle_occurrences (F : CNF V) (c : Clone F) : occurrences (cycle F) c=2 := by
  classical
  simp only [occurrences,cycle,List.countP_flatten,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,List.countP_cons,List.countP_nil,zero_add,decide_eq_true_eq]
  rw [Finset.sum_add_distrib]
  have h1 := indicator_equiv (Fintype.equivFin (Clone F)).symm c
  have h2 := indicator_equiv ((Fintype.equivFin (Clone F)).symm.trans (next F)) c
  have h2' : (∑ a, if next F ((Fintype.equivFin (Clone F)).symm a)=c then 1 else 0)=1 := h2
  rw [h2',h1]

theorem occurrence_three (F : CNF V) (c : Clone F) : occurrences (encode F) c≤3 := by
  rw [encode,occurrences_append,cycle_occurrences]
  have h := source_occurrences F c
  omega

theorem bounded_occurrence_parsimonious (F : CNF V) (hF : ∀ c∈F, c.length≤3) :
    (∀ c∈encode F, c.length≤3) ∧ (∀ v, occurrences (encode F) v≤3) ∧
    Fintype.card (Clone F)=Fintype.card V+(F.map List.length).sum ∧
    (encode F).length=F.length+Fintype.card V+(F.map List.length).sum ∧
    Nat.card {y : Clone F → Bool // Holds (encode F) y}=
      Nat.card {x : V → Bool // Holds F x} :=
  ⟨encode_width F hF,occurrence_three F,clone_card F,encode_size F,parsimonious F⟩

#print axioms source_occurrences
#print axioms cycle_occurrences
#print axioms occurrence_three
#print axioms bounded_occurrence_parsimonious

end Paper7.CNFCloning
