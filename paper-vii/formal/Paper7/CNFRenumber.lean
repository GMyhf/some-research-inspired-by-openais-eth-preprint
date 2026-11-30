import Paper7.WeightedCNF

/-! Equivariant renumbering of every declared variable, including unused
variables. Numerical weighting is preserved without a hidden multiplicity. -/

namespace Paper7.CNFRenumber

open DefinitionalCNF
open scoped BigOperators Classical

variable {V W : Type} [Fintype V] [Fintype W]

noncomputable def models (F : CNF V) (e : V ≃ W) :
    {x : V → Bool // Holds F x} ≃ {y : W → Bool // Holds (rename e F) y} where
  toFun x := ⟨fun w => x.val (e.symm w),by
    rw [holds_rename]
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using x.property⟩
  invFun y := ⟨fun v => y.val (e v),(holds_rename e F y.val).mp y.property⟩
  left_inv x := by apply Subtype.ext; funext v; simp
  right_inv y := by apply Subtype.ext; funext w; simp

omit [Fintype V] [Fintype W] in
theorem clauses (F : CNF V) (e : V ≃ W) : (rename e F).length=F.length := by
  simp [rename]

omit [Fintype V] [Fintype W] in
theorem literals (F : CNF V) (e : V ≃ W) :
    ((rename e F).map List.length).sum=(F.map List.length).sum := by
  simp [rename,List.map_map,Function.comp_def]

theorem weighted (F : CNF V) (e : V ≃ W) {R : Type*} [CommSemiring R]
    (u : V → Bool → R) :
    (∑ y : {y : W → Bool // Holds (rename e F) y}, ∏ w, u (e.symm w) (y.val w))=
      ∑ x : {x : V → Bool // Holds F x}, ∏ v, u v (x.val v) := by
  rw [← Equiv.sum_comp (models F e) (fun y => ∏ w, u (e.symm w) (y.val w))]
  apply Finset.sum_congr rfl
  intro x _
  exact Equiv.prod_comp e.symm (fun v => u v (x.val v))

theorem natural_compiler (F : CNF V) (B : ℕ) (u : V → Bool → ℕ)
    (hu : ∀ v b, u v b<2^B) :
    ∃ (n : ℕ) (p : SharedCircuit.Program
      (SharedCircuit.BoolGate (WeightedCNF.Input (fun _ : Fin (Fintype.card V) => B))) n)
      (out : Fin n),
      n≤5*(F.map List.length).sum+3*F.length+46*(Fintype.card V*B)+
        14*Fintype.card V+4 ∧
      (withOutput p out).length≤3*n+1 ∧
      (∀ c∈withOutput p out,c.length≤3) ∧
      Nat.card {v : WeightedCNF.Input (fun _ : Fin (Fintype.card V) => B) ⊕ Fin n → Bool //
        Holds (withOutput p out) v}=
        ∑ x : {x : V → Bool // Holds F x}, ∏ v, u v (x.val v) := by
  let e := Fintype.equivFin V
  obtain ⟨n,p,out,hn,hc,hw,hval⟩ := WeightedCNF.cnf_weighted_width_three
    (fun _ : Fin (Fintype.card V) => B) (fun i b => u (e.symm i) b)
      (fun i b => hu (e.symm i) b) (rename e F)
  refine ⟨n,p,out,?_,hc,hw,?_⟩
  · simpa only [literals,clauses,Finset.sum_const,Fintype.card_fin,
      Finset.card_univ,smul_eq_mul] using hn
  · rw [hval]
    convert weighted F e u using 1
    apply Finset.sum_congr
    · ext x; simp
    · intro x _; rfl

#print axioms models
#print axioms weighted
#print axioms natural_compiler

end Paper7.CNFRenumber
