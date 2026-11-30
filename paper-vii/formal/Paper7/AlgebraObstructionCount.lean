import Paper7.AlgebraObstructionMatrix

/-! Stars and bars for the actual parameter and homogeneous coefficient coordinates. -/

namespace Paper7.NativeObstruction

open Finset

private theorem degree_eq_sum {J : Type} [Fintype J] (a : J→₀ℕ) : a.degree=∑j,a j := by
  exact Finsupp.sum_fintype a (fun (_ : J) (n : ℕ) => n) (fun _ => rfl)

noncomputable def columnsEquiv (J : Type) [Fintype J] (k : ℕ) : Columns J k ≃ MaskRank.Comp (Fintype.card J) k := by
  classical
  let e := Fintype.equivFin J
  refine {
    toFun := fun a => ⟨a.val ∘ e.symm,?_⟩
    invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm (f.val ∘ e),?_⟩
    left_inv := fun a => ?_
    right_inv := fun f => ?_ }
  · change (∑i,a.val (e.symm i))≤k
    rw [e.symm.sum_comp,←degree_eq_sum]
    exact a.property
  · rw [degree_eq_sum]
    simpa [Function.comp_def,Finsupp.equivFunOnFinite_symm_apply_toFun,e.sum_comp] using f.property
  · apply Subtype.ext; ext j; simp [Function.comp_def]
  · apply Subtype.ext; funext j; simp [Function.comp_def]

theorem columns_card (J : Type) [Fintype J] (k : ℕ) : Fintype.card (Columns J k)=(Fintype.card J+k).choose k := by
  rw [←Nat.card_eq_fintype_card,Nat.card_congr (columnsEquiv J k),MaskRank.comp_card]

noncomputable def degreeEquiv (m D : ℕ) : {a : Fin m→₀ℕ // a.degree=D} ≃ MaskRank.ExactComp m D where
  toFun a := ⟨a.val,by rw [←degree_eq_sum]; exact a.property⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm f.val,by simpa [degree_eq_sum] using f.property⟩
  left_inv a := by apply Subtype.ext; ext j; rfl
  right_inv f := by apply Subtype.ext; rfl

theorem degree_card (m D : ℕ) : Nat.card {a : Fin m→₀ℕ // a.degree=D}=(m+D-1).choose D := by
  rw [Nat.card_congr (degreeEquiv m D),←Nat.card_congr (Sym.equivNatSumOfFintype (Fin m) D),
    Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_fin]

#print axioms columns_card
#print axioms degree_card

end Paper7.NativeObstruction
