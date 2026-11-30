import Paper7.TruthPins

namespace Paper7.TruthPartialPins

open TruthComposition DefinitionalCNF
open scoped Classical

variable {I J : Type} [Fintype I]

noncomputable def pins (n : ℕ) (x : I → Bool) : CNF ((I ⊕ J) ⊕ Fin n) :=
  Finset.univ.toList.map (fun i => [(.inl (.inl i),x i)])

theorem pin_value (n : ℕ) (x : I → Bool) (y : (I ⊕ J) ⊕ Fin n → Bool) :
    Holds (pins n x) y ↔ (fun i => y (.inl (.inl i)))=x := by
  have hv (i : I) : clauseValue y [(.inl (.inl i),x i)]=true ↔ y (.inl (.inl i))=x i := by
    cases x i <;> simp [clauseValue,literalValue]
  simp only [pins,Holds,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,
    forall_const,hv,funext_iff]

noncomputable def formula (c : Circuit (I ⊕ J)) (x : I → Bool) : CNF ((I ⊕ J) ⊕ Fin c.length) :=
  TruthCNF.withOutput c.body c.output ++ pins c.length x

theorem model (c : Circuit (I ⊕ J)) (x : I → Bool)
    (y : (I ⊕ J) ⊕ Fin c.length → Bool) (hy : Holds (formula c x) y) :
    y=TruthPins.canonical c (Sum.elim x (fun j => y (.inl (.inr j)))) ∧
      c.eval (Sum.elim x (fun j => y (.inl (.inr j))))=true := by
  obtain ⟨hc,hp⟩ := (holds_append _ _ _).mp hy
  have hx := (pin_value c.length x y).mp hp
  have he : Sum.elim (Sum.elim x (fun j => y (.inl (.inr j)))) (fun j => y (.inr j))=y := by
    funext a
    cases a with
    | inr j => rfl
    | inl a => cases a with
      | inl i => exact (congrFun hx i).symm
      | inr j => rfl
  have hh := (TruthCNF.output_characterization c.body c.output _ _).mp (he ▸ hc)
  refine ⟨?_,hh.2⟩
  rw [← he,hh.1]
  rfl

theorem canonical_model (c : Circuit (I ⊕ J)) (x : I → Bool) (w : J → Bool)
    (h : c.eval (Sum.elim x w)=true) :
    Holds (formula c x) (TruthPins.canonical c (Sum.elim x w)) := by
  apply (holds_append _ _ _).mpr
  refine ⟨(TruthCNF.output_characterization c.body c.output _ _).mpr ⟨rfl,h⟩,?_⟩
  exact (pin_value c.length x _).mpr rfl

noncomputable def solutionEquiv (c : Circuit (I ⊕ J)) (x : I → Bool) :
    {y : (I ⊕ J) ⊕ Fin c.length → Bool // Holds (formula c x) y} ≃
      {w : J → Bool // c.eval (Sum.elim x w)=true} where
  toFun y := ⟨fun j => y.val (.inl (.inr j)),(model c x y.val y.property).2⟩
  invFun w := ⟨TruthPins.canonical c (Sum.elim x w.val),canonical_model c x w.val w.property⟩
  left_inv y := Subtype.ext (model c x y.val y.property).1.symm
  right_inv _ := rfl

theorem exact_count (c : Circuit (I ⊕ J)) (x : I → Bool) :
    Nat.card {y : (I ⊕ J) ⊕ Fin c.length → Bool // Holds (formula c x) y}=
      Nat.card {w : J → Bool // c.eval (Sum.elim x w)=true} :=
  Nat.card_congr (solutionEquiv c x)

theorem formula_size (c : Circuit (I ⊕ J)) (x : I → Bool) :
    (formula c x).length≤4*c.length+1+Fintype.card I ∧
      ∀ d∈formula c x, d.length≤3 := by
  have hs := TruthCNF.output_size c.body c.output
  constructor
  · simpa only [formula,List.length_append,pins,List.length_map,Finset.length_toList,
      Finset.card_univ] using Nat.add_le_add_right hs.1 (Fintype.card I)
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hs.2 d hd
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
      simp

#print axioms model
#print axioms canonical_model
#print axioms solutionEquiv
#print axioms exact_count
#print axioms formula_size

end Paper7.TruthPartialPins
