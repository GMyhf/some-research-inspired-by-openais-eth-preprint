import Paper7.MainReconstruction
import Paper7.CNFCloningWeights
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Actual CNF clauses as incidence polynomials. Combined with the occurrence
compiler they yield the original weighted formula on every supplied valid design. -/

namespace Paper7.MainCNF
open scoped BigOperators Polynomial
open MainGroups DefinitionalCNF

variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] [Algebra ℚ R]

def assignment (A:Finset V) (v:V) := decide (v∈A)

def assignments : Finset V ≃ (V→Bool) where
  toFun := assignment
  invFun x := Finset.univ.filter (fun v => x v)
  left_inv A := by ext v; simp [assignment]
  right_inv x := by funext v; simp [assignment]

abbrev Inputs (C : CNF V) (f : Fin C.length) := Fin C[f.val].length

def coord (C : CNF V) (i : Σ f,Inputs C f) : V := C[i.1.val][i.2.val].1

noncomputable def reject (c : Clause V) (j : Fin c.length) : MvPolynomial (Fin c.length) R :=
  if c[j.val].2 then 1-MvPolynomial.X j else MvPolynomial.X j

noncomputable def clausePoly (c : Clause V) : MvPolynomial (Fin c.length) R := 1-∏ j, reject c j

noncomputable def factors (C : CNF V) (f : Fin C.length) : MvPolynomial (Inputs C f) R := clausePoly C[f.val]

omit [Fintype V] [Algebra ℚ R] in
theorem clause_val (c : Clause V) (A : Finset V) :
    MvPolynomial.eval (fun j : Fin c.length => MainDifferences.point A c[j.val].1) (clausePoly (R := R) c)=
    if clauseValue (assignment A) c then 1 else 0 := by
  classical
  rw [clausePoly,map_sub,map_one,map_prod]
  have he (j : Fin c.length) :
      MvPolynomial.eval (fun i : Fin c.length => MainDifferences.point A c[i.val].1) (reject (R := R) c j)=
        if literalValue (assignment A) c[j.val] then 0 else 1 := by
    by_cases sign : c[j.val].2 <;> by_cases bit:c[j.val].1∈A <;> simp [reject,literalValue,sign,bit,assignment,MainDifferences.point]
  simp_rw [he]
  have hmem : (∀j : Fin c.length, ¬literalValue (assignment A) c[j.val]) ↔ clauseValue (assignment A) c=false := by
    simp only [clauseValue,List.any_eq_false]
    exact ⟨fun h v hv => by obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv; exact h ⟨i,hi⟩,
      fun h i => h _ (List.getElem_mem ..)⟩
  have hi (j : Fin c.length) : (if literalValue (assignment A) c[j.val] then (0:R) else 1)=
      if ¬literalValue (assignment A) c[j.val] then 1 else 0 := by split <;> simp_all
  simp_rw [hi]
  simp only [Fintype.prod_boole,hmem]
  cases clauseValue (assignment A) c <;> simp

omit [Fintype V] [DecidableEq V] [Algebra ℚ R] in
theorem clause_degree (c : Clause V) : (clausePoly (R := R) c).totalDegree ≤ c.length := by
  classical
  cases subsingleton_or_nontrivial R with
  | inl _ => rw [Subsingleton.elim (clausePoly (R := R) c) 0]; simp
  | inr _ =>
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le (by simp)
    apply (MvPolynomial.totalDegree_finset_prod _ _).trans
    calc
      _ ≤ ∑ _j : Fin c.length, 1 := Finset.sum_le_sum (fun j _ => by
        unfold reject
        split
        · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
        · simp)
      _ = _ := by simp

omit [Fintype V] [DecidableEq V] [Algebra ℚ R] in
theorem formula_degree (C : CNF V) : (whole (factors (R := R) C)).totalDegree≤(C.map List.length).sum := by
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ f : Fin C.length, C[f.val].length := Finset.sum_le_sum (fun f _ =>
      (MvPolynomial.totalDegree_rename_le _ _).trans (clause_degree C[f.val]))
    _ = _ := by rw [← List.sum_ofFn]; exact congrArg List.sum (List.ofFn_getElem_eq_map C List.length)

omit [Fintype V] [Algebra ℚ R] in
theorem formula_val (C : CNF V) (A : Finset V) :
    MvPolynomial.eval (fun i => MainDifferences.point A (coord C i)) (whole (factors (R := R) C))=
      if C.all (clauseValue (assignment A)) then 1 else 0 := by
  classical
  rw [whole,map_prod]
  have h (f:Fin C.length) :
      MvPolynomial.eval (fun i => MainDifferences.point A (coord C i))
        (MvPolynomial.rename (Sigma.mk f) (factors (R := R) C f)) =
        if clauseValue (assignment A) C[f.val] then 1 else 0 := by
    rw [MvPolynomial.eval_rename]
    exact clause_val _ _
  simp_rw [h]
  rw [Fintype.prod_boole]
  have hh : (∀f:Fin C.length, clauseValue (assignment A) C[f.val]=true) ↔ C.all (clauseValue (assignment A))=true := by
    simp only [List.all_eq_true]
    exact ⟨fun h v hv => by obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv; exact h ⟨i,hi⟩,
      fun h i => h _ (List.getElem_mem ..)⟩
  simp only [hh]

omit [Algebra ℚ R] in
theorem weighted_semantics (C : CNF V) (weight : V→Bool→R) :
    ∑ A, mark weight A * MvPolynomial.eval (fun i => MainDifferences.point A (coord C i)) (whole (factors C)) =
      ∑ x : {x : V→Bool // Holds C x}, ∏ v, weight v (x.val v) := by
  classical
  simp_rw [formula_val]
  let W (x : V→Bool) := ∏ v, weight v (x v)
  let G (x:V→Bool) := if Holds C x then W x else 0
  have hh x : C.all (clauseValue x)=true ↔ Holds C x := by simp [Holds]
  calc
    _ = ∑ A, G (assignments A) := by
      apply Finset.sum_congr rfl
      intro A _
      change W (assignment A)*(if C.all (clauseValue (assignment A)) then 1 else 0) = if Holds C (assignment A) then W (assignment A) else 0
      by_cases hv : Holds C (assignment A)
      · rw [if_pos hv,if_pos ((hh _).2 hv),mul_one]
      · rw [if_neg hv,if_neg (fun z => hv ((hh _).1 z)),mul_zero]
    _ = ∑ x, G x := assignments.sum_comp G
    _ = _ := by
      rw [show (∑ x, G x)=∑ x∈Finset.univ.filter (fun x => Holds C x), W x by rw [Finset.sum_filter]]
      rw [← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

end Paper7.MainCNF

#print axioms Paper7.MainCNF.formula_degree
#print axioms Paper7.MainCNF.weighted_semantics
