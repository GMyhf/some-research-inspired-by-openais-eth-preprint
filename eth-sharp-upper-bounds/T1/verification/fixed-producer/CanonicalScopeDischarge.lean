import TypedRowBinding
import SharpFixedOrderedCanonical

namespace SharpETH.Fixed.Producer
open SharpETH.Fixed.CodeNormalization

theorem orderedClauses_length (p : LegalClauseBank) {F : Formula (Fin p.n)}
    (r : entireCodeRelation p.n p.rows F) :
    (orderedClauses r).length = p.rows.length := by
  simp [orderedClauses]

theorem physical_row_reencodes (p : LegalClauseBank) {F : Formula (Fin p.n)}
    (r : entireCodeRelation p.n p.rows F) (canonical : physicallyCanonical p.rows)
    (i : Fin p.rows.length) :
    clauseCodes ((orderedClauses r).get (Fin.cast (orderedClauses_length p r).symm i)).val =
      p.rows.get i := by
  have h := congrArg (fun ls : List (List Nat) => ls[i.val]?) (ordered_reencodes r canonical)
  have hi : i.val < (orderedClauses r).length := by
    rw [orderedClauses_length p r]
    exact i.isLt
  simpa [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt,
    List.get_eq_getElem] using h

theorem code_variable {n : Nat} (l : Fin n × Bool) :
    encodePair l / 2 = l.1.val := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp only [encodePair,Bool.toNat_false,Bool.toNat_true] <;> omega

/-- Every actual numeric row and the same-ordinal typed row produce the
same variable scope. The polarity remains in the literal code; only this
scope calculation projects it out. -/
theorem canonical_scope_match (p : LegalClauseBank) {F : Formula (Fin p.n)}
    (r : entireCodeRelation p.n p.rows F) (canonical : physicallyCanonical p.rows) :
    ScopeMatch p (orderedClauses r) (orderedClauses_length p r).symm := by
  intro i j
  rw [← physical_row_reencodes p r canonical i]
  simp only [clauseCodes,Finset.mem_sort,Finset.mem_image,SharpETH.Fixed.scope]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,hj⟩
    exact ⟨l,hl,Fin.ext (by simpa only [code_variable] using hj)⟩
  · rintro ⟨l,hl,hj⟩
    exact ⟨encodePair l,⟨l,hl,rfl⟩,(code_variable l).trans (congrArg Fin.val hj)⟩

#print axioms orderedClauses_length
#print axioms physical_row_reencodes
#print axioms canonical_scope_match
end SharpETH.Fixed.Producer
