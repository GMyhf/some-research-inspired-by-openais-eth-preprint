import Paper7.WireCopies
import Paper7.CNFCloningWeights

set_option maxHeartbeats 1000000

/-! The real bipartite occurrence graph of an arbitrary weighted CNF.
Each literal occurrence is one edge, with exactly a variable endpoint
and a clause endpoint. -/

namespace Paper7.CNFPortNetwork

open DefinitionalCNF CNFCloning PortPolynomial
open scoped BigOperators Classical

variable {V R : Type} [Fintype V] [CommRing R]

noncomputable local instance positionDecidable (F : CNF V) : DecidableEq (Position F) :=
  fun _ _ => Classical.propDecidable _

abbrev clauseEnd (F : CNF V) (p : Position F) : Fin F.length := p.1

noncomputable def clauseTable (F : CNF V) (c : Fin F.length)
    (x : Port (clauseEnd F) c → Bool) : R :=
  if (List.ofFn (fun j : Fin (F[c].length) =>
    if F[c][j].2 then x ⟨⟨c,j⟩,rfl⟩ else !(x ⟨⟨c,j⟩,rfl⟩))).any id then 1 else 0

omit [Fintype V] in
theorem clause_value (F : CNF V) (c : Fin F.length) (z : V → Bool) :
    clauseTable (R:=R) F c (fun e => z (owner F e.val))=
      if clauseValue z F[c] then 1 else 0 := by
  have he : (List.ofFn (fun j : Fin (F[c].length) =>
      if F[c][j].2 then z (owner F ⟨c,j⟩) else !(z (owner F ⟨c,j⟩))))=
      F[c].map (literalValue z) := by
    exact List.ofFn_getElem_eq_map F[c] (literalValue z)
  rw [clauseTable,he,List.any_map]
  rfl

omit [Fintype V] in
theorem clause_product (F : CNF V) (z : V → Bool) :
    (∏ c,clauseTable (R:=R) F c (fun e => z (owner F e.val)))=
      if Holds F z then 1 else 0 := by
  simp_rw [clause_value]
  by_cases h : Holds F z
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro c _
    rw [h F[c] (List.getElem_mem _),if_pos rfl]
  · rw [if_neg h]
    have hh : ∃ c∈F,clauseValue z c≠true := by simpa [Holds] using h
    obtain ⟨c,hc,hc'⟩ := hh
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨i,hi⟩) (if_neg hc')

noncomputable def contraction (F : CNF V) (U : V → Bool → R) : R :=
  ∑ x : Position F → Bool,
    (∏ v, WireCopies.table (owner F) U v (fun e => x e.val))*
      ∏ c,clauseTable F c (fun e => x e.val)

theorem weighted_sum (F : CNF V) (U : V → Bool → R) :
    contraction F U=∑ z : V → Bool, if Holds F z then ∏ v,U v (z v) else 0 := by
  have hh := WireCopies.contraction (owner F) U (fun x => ∏ c,clauseTable F c (fun e => x e.val))
  calc
    _=∑ z : V → Bool,(∏ v,U v (z v))*
      ∏ c,clauseTable F c (fun e => z (owner F e.val)) := by
      unfold contraction
      convert hh using 1
    _=_ := by simp_rw [clause_product,mul_ite,mul_one,mul_zero]

theorem models_sum (F : CNF V) (U : V → Bool → R) :
    contraction F U=∑ z : {z : V → Bool // Holds F z}, ∏ v,U v (z.val v) := by
  rw [weighted_sum,← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

noncomputable def polynomial (F : CNF V) (U : V → Bool → R) : MvPolynomial (Position F) R :=
  product (owner F) (clauseEnd F) (WireCopies.table (owner F) U) (clauseTable F)

theorem degree_two (F : CNF V) (U : V → Bool → R) (e : Position F) :
    (polynomial F U).degreeOf e≤2 := product_degree _ _ _ _ e

theorem coefficient (F : CNF V) (U : V → Bool → R) :
    MvPolynomial.coeff (BoxTop.exponent 1) (BooleanMultilinear.linearize (polynomial F U))=
      ∑ z : {z : V → Bool // Holds F z}, ∏ v,U v (z.val v) := by
  have hh := top_contraction (owner F) (clauseEnd F) (WireCopies.table (owner F) U) (clauseTable F)
  calc
    _=∑ x : Position F → Bool,
        (∏ v, WireCopies.table (owner F) U v (fun e => x e.val))*
          ∏ c,clauseTable F c (fun e => x e.val) := by
      exact hh
    _=_ := models_sum F U

#print axioms clause_value
#print axioms clause_product
#print axioms models_sum
#print axioms degree_two
#print axioms coefficient

end Paper7.CNFPortNetwork
