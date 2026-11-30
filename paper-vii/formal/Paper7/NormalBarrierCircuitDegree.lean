import Paper7.NormalBarrierCircuitWindow
import Paper7.CNFCloningOccurrences
import Paper7.FinitePrecisionExposingCapacity

/-! Literal positions and their source-row degrees. Distinct private
signs attach only to original representative roots, each of which
already occurs twice in its implication cycle. -/

noncomputable section
namespace Paper7.NormalBarrier.CircuitOrdinary
open SharedCircuit TruthComposition DefinitionalCNF CNFCloning Finset
open scoped BigOperators Classical
variable {A I:Type} [Fintype A] [Fintype I] (F:CNF A) (p:I→A)

theorem count_fn {α:Type} (p:α→Bool) (n:ℕ) (f:Fin n→α) :
    (List.ofFn f).countP p=∑i,if p (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.countP_cons,ih,Fin.sum_univ_succ]; omega

theorem list_count {α:Type} (f:α→Bool) (L:List α) :
    L.countP f=∑i:Fin L.length,if f L[i] then 1 else 0 := by
  have e:=count_fn f L.length (fun i=>L[(i:ℕ)])
  rw [List.ofFn_getElem] at e; exact e

omit [Fintype A] in
theorem occurrences_card [DecidableEq A] (a:A) : Fintype.card (Fiber F a)=occurrences F a := by
  classical
  change Fintype.card {q:Position F // owner F q=a}=_
  rw [Fintype.card_subtype,Finset.card_filter,Fintype.sum_sigma]
  rw [occurrences,List.countP_flatten,←List.ofFn_getElem_eq_map,List.sum_ofFn]
  simp only [owner,list_count,decide_eq_true_eq]; rfl

omit [Fintype A] in
theorem root_in_source [DecidableEq A] (a:A) : occurrences (source F) (root F a)=0 := by
  classical
  have ne (q:Position F) : copy F q≠root F a := by
    intro eq; have h:=congrArg (decode F) eq; rw [decode_copy,decode_root] at h; contradiction
  simp only [occurrences,source,List.countP_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  simp only [count_fn,decide_eq_true_eq,ne,if_false,Finset.sum_const_zero]

theorem root_in_clone [DecidableEq A] (a:A) : occurrences (CNFCloning.encode F) (root F a)=2 := by
  rw [CNFCloning.encode,occurrences_append,root_in_source,cycle_occurrences,Nat.zero_add]

abbrev Row (v:Site (I:=I) F) := {q:Edge (I:=I) F×Bool // incidence F p q=v}

def variableRow (a:A) : Row F p (.inl a) ≃ ((Fiber F a) ⊕ {i:I // p i=a}) where
  toFun q := match q with
    | ⟨(.inl e,false),h⟩ => .inl ⟨e,Sum.inl.inj h⟩
    | ⟨(.inr i,false),h⟩ => .inr ⟨i,Sum.inl.inj h⟩
    | ⟨(_,true),h⟩ => False.elim (Sum.noConfusion h)
  invFun
    | .inl q => ⟨(.inl q.val,false),congrArg Sum.inl q.property⟩
    | .inr i => ⟨(.inr i.val,false),congrArg Sum.inl i.property⟩
  left_inv := by rintro ⟨⟨e,b⟩,h⟩; cases b <;> cases e <;> first | rfl | exact False.elim (Sum.noConfusion h)
  right_inv := by rintro (x|x) <;> rfl

def clauseRow (j:Fin F.length) (i:Fin F[j].length) : Row F p (.inr (.inl j)) := ⟨(.inl ⟨j,i⟩,true),rfl⟩
omit [Fintype A] [Fintype I] in
theorem clause_onto (j:Fin F.length) : Function.Surjective (clauseRow F p j) := by
  rintro ⟨⟨e,b⟩,h⟩; cases b with
  | false => exact False.elim (Sum.noConfusion h)
  | true => rcases e with ⟨j',i⟩|i
            · obtain rfl : j'=j:=Sum.inl.inj (Sum.inr.inj h); exact ⟨i,rfl⟩
            · exact False.elim (Sum.noConfusion (Sum.inr.inj h))

omit [Fintype A] [Fintype I] in
theorem private_onto (i:I) : Function.Surjective (fun _:Unit=>(⟨(.inr i,true),rfl⟩:Row F p (.inr (.inr i)))) := by
  rintro ⟨⟨e,b⟩,h⟩; cases b with
  | false => exact False.elim (Sum.noConfusion h)
  | true => rcases e with q|i'
            · exact False.elim (Sum.noConfusion (Sum.inr.inj h))
            · obtain rfl : i'=i:=Sum.inr.inj (Sum.inr.inj h); exact ⟨(),rfl⟩

variable (C:Circuit I)

theorem degree_three (v:V C) : Fintype.card {q:E C×Bool // own C q=v}≤3 := by
  classical
  rcases v with a|j|i
  · rw [Fintype.card_congr (variableRow (cloned C) (slot C) a),Fintype.card_sum,occurrences_card]
    by_cases hp:∃i,slot C i=a
    · obtain ⟨i,rfl⟩:=hp
      have ident : ∀j:I,slot C j=slot C i ↔ j=i := by
        intro j; exact ⟨fun e=>Sum.inl.inj (congrArg Sigma.fst e),fun e=>congrArg (slot C) e⟩
      have one : Fintype.card {j:I // slot C j=slot C i}=1 := by
        let e : {j:I // slot C j=slot C i}≃Unit:={
          toFun:=fun _=>()
          invFun:=fun _=>⟨i,rfl⟩
          left_inv:=fun q=>Subtype.ext ((ident q.val).mp q.property).symm
          right_inv:=fun _=>rfl }
        exact (Fintype.card_congr e).trans Fintype.card_unit
      rw [one]; exact Nat.add_le_add_right (le_of_eq (root_in_clone (baseFormula C) (.inl i))) 1
    · have none : ∀i,slot C i≠a:=fun i h=>hp ⟨i,h⟩
      rw [Fintype.card_subtype]; simp only [none,Finset.filter_false,Finset.card_empty,Nat.add_zero]
      exact occurrence_three (baseFormula C) a
  · have len:=CNFCloning.encode_width (baseFormula C) (TruthCNF.output_size C.body C.output).2 (cloned C)[j] (List.getElem_mem ..)
    exact (Fintype.card_le_of_surjective _ (clause_onto (cloned C) (slot C) j)).trans (by simpa using len)
  · have le:=Fintype.card_le_of_surjective _ (private_onto (cloned C) (slot C) i)
    exact le.trans (by decide)

end Paper7.NormalBarrier.CircuitOrdinary

#print axioms Paper7.NormalBarrier.CircuitOrdinary.degree_three
