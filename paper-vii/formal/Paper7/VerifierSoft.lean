import Paper7.CNFArithmeticWitness
import Paper7.UniversalPadding

namespace Paper7.VerifierSoft

open MvPolynomial DefinitionalCNF TruthComposition
open scoped BigOperators Classical

variable {I R S : Type} [Fintype I] [CommRing R] [CommRing S]

noncomputable def count (f : (I → Bool) → Bool) (U : I → Bool → R) : R :=
  ∑ x : I → Bool, if f x then ∏ i,U i (x i) else 0

noncomputable def polynomial (f : (I → Bool) → Bool) : MvPolynomial (I×Bool) R :=
  count f (fun i b => X (i,b))

theorem apply_polynomial (f : (I → Bool) → Bool) (q : R →+* S) (U : I → Bool → S) :
    eval₂ q (fun z : I×Bool => U z.1 z.2) (polynomial (R:=R) f)=count f U := by
  change eval₂Hom q (fun z : I×Bool => U z.1 z.2) (polynomial (R:=R) f)=count f U
  simp only [polynomial,count,map_sum,apply_ite,map_prod,eval₂Hom_X',map_zero]

theorem models (c : Circuit I) (U : I → Bool → R) :
    (∑ y : {y : I ⊕ Fin c.length → Bool // Holds (TruthCNF.withOutput c.body c.output) y},
      ∏ i,U i (y.val (.inl i)))=count c.eval U := by
  have hh := Equiv.sum_comp (TruthCNF.solutionEquiv c.body c.output)
    (fun x => ∏ i,U i (x.val i))
  calc
    _=∑ x : {x : I → Bool // c.eval x=true},∏ i,U i (x.val i) := hh
    _=_ := by
      rw [count,← Finset.sum_filter]
      exact (Finset.sum_subtype (p:=fun x : I → Bool => c.eval x=true)
        (Finset.univ.filter (fun x => c.eval x=true)) (by intro x; simp)
        (fun x => ∏ i,U i (x i))).symm

theorem witness_sum (c : Circuit I) (U : I → Bool → R) :
    (∑ y : I ⊕ Fin c.length → Bool,
      (CNFArithmeticWitness.witness (R:=R) (TruthCNF.withOutput c.body c.output) Sum.inl).compile.evalMap
        (RingHom.id R) (CNFArithmeticWitness.assignment U y) ())=count c.eval U := by
  simp_rw [CNFArithmeticWitness.witness_value]
  calc
    _=∑ y : {y : I ⊕ Fin c.length → Bool // Holds (TruthCNF.withOutput c.body c.output) y},
        ∏ i,U i (y.val (.inl i)) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _=_ := models c U

theorem witness_symbolic (c : Circuit I) :
    (∑ y : I ⊕ Fin c.length → Bool,
      (CNFArithmeticWitness.witness (R:=R) (TruthCNF.withOutput c.body c.output) Sum.inl).compile.evalMap
        C (CNFArithmeticWitness.assignment (fun i b => (X (i,b) : MvPolynomial (I×Bool) R)) y) ())=
      polynomial (R:=R) c.eval := by
  simp_rw [CNFArithmeticWitness.witness_value]
  calc
    _=∑ y : {y : I ⊕ Fin c.length → Bool // Holds (TruthCNF.withOutput c.body c.output) y},
        ∏ i,(X (i,y.val (.inl i)) : MvPolynomial (I×Bool) R) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _=_ := models c (fun i b => X (i,b))

variable {D Z : Type} [Fintype D] [Fintype Z]

noncomputable def pinned (d : D → Bool) (U : Z → Bool → R) : D⊕Z → Bool → R :=
  Sum.elim (fun j b => if b=d j then 1 else 0) U

theorem delta (a d : D → Bool) :
    (∏ i : D,if a i=d i then (1:R) else 0)=if a=d then 1 else 0 := by
  by_cases h : a=d
  · subst a; simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem pin_count (f : (D⊕Z → Bool) → Bool) (d : D → Bool) (U : Z → Bool → R) :
    count f (pinned d U)=count (fun z => f (Sum.elim d z)) U := by
  have ht (a : D → Bool) (z : Z → Bool) :
      (if f (Sum.elim a z) then
        ∏ i,pinned d U i ((Sum.elim a z) i) else 0)=
      if a=d then (if f (Sum.elim d z) then ∏ i,U i (z i) else 0) else 0 := by
    rw [Fintype.prod_sum_type]
    change (if f (Sum.elim a z) then (∏ i : D,if a i=d i then (1:R) else 0)*∏ i : Z,U i (z i) else 0)=_
    rw [delta]
    by_cases h : a=d
    · subst a; simp
    · simp [h]
  calc
    _=∑ a : D → Bool,∑ z : Z → Bool,
        if f (Sum.elim a z) then ∏ i,pinned d U i ((Sum.elim a z) i) else 0 := by
      rw [count,← Fintype.sum_prod_type (fun a : (D → Bool)×(Z → Bool) =>
        if f (Sum.elim a.1 a.2) then ∏ i,pinned d U i ((Sum.elim a.1 a.2) i) else 0)]
      symm
      have he := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow D Z Bool).symm
        (fun a : (D → Bool)×(Z → Bool) =>
          if f (Sum.elim a.1 a.2) then ∏ i,pinned d U i ((Sum.elim a.1 a.2) i) else 0)
        (fun x => if f x then ∏ i,pinned d U i (x i) else 0) (fun _ => rfl)
      apply he.trans
      apply Finset.sum_congr
      · ext x; simp
      · intro x _; rfl
    _=_ := by simp_rw [ht]; simp [count]

theorem hard_value (f : (I → Bool) → Bool) (x : I → Bool) :
    count f (fun i b => if b=x i then (1:R) else 0)=if f x then 1 else 0 := by
  simp only [count,delta]
  have ht (y : I → Bool) : (if f y then (if y=x then (1:R) else 0) else 0)=
      if y=x then (if f x then 1 else 0) else 0 := by
    by_cases h : y=x
    · subst y; simp
    · simp [h]
  simp_rw [ht]
  simp

#print axioms witness_symbolic
#print axioms pin_count
#print axioms hard_value

end Paper7.VerifierSoft
