import ComparatorInputBridge

namespace SharpETH.Crosswalk.Input
open OAI.Algorithms.SubexponentialSAT SharpETH.Fixed
open CanonicalDispatch CodeNormalization SharpUpper.Canonical
noncomputable section

/-- The set-valued formula representation itself is equivalent, not only
mapped injectively. Constructor field names are different. -/
def formulaEquiv (V : Type) : SAT.CNF V ≃ Formula V :=
  (literalEquiv V).finsetCongr.finsetCongr

theorem formulaEquiv_apply {V : Type} (F : SAT.CNF V) :
    formulaEquiv V F = formulaMap F := rfl

theorem formulaMap_inv {V : Type} (F : Formula V) :
    formulaMap ((formulaEquiv V).symm F) = F :=
  (formulaEquiv V).apply_symm_apply F

theorem parse_exact {n : Nat} (F : SAT.CNF (Fin n)) :
    SharpUpper.Canonical.parse (Encoding.encodeCNF F) = some (n,Encoding.cnfNumbers F) := by
  rw [← word]
  exact parse_source _ _

/-- In the reverse direction the local physically canonical row list is in
general only a permutation of the comparator's globally sorted rows. -/
theorem reverse_rows_perm (i : CanonicalDispatch.Input) (h : physicallyCanonical i.rows) :
    List.Perm i.rows (Encoding.cnfNumbers ((formulaEquiv _).symm i.F)) := by
  rw [← formula_codes,formulaMap_inv]
  apply (List.perm_ext_iff_of_nodup h.1 (formulaCodes_physicallyCanonical i.F).1).2
  intro r
  change r ∈ i.rows ↔ r ∈ (i.F.image clauseCodes).sort (· ≤ ·)
  rw [Finset.mem_sort]
  constructor
  · intro hr
    obtain ⟨C,hC,hrC⟩ := i.exactRows.1 _ hr
    exact Finset.mem_image.mpr ⟨C,hC,(row_eq_clauseCodes (h.2 r hr) hrC).symm⟩
  · intro hr
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨r,hr,hrC⟩ := i.exactRows.2 C hC
    rwa [← row_eq_clauseCodes (h.2 r hr) hrC]

/-- Consequence for the entire physical input word: absence of a global
clause-order hypothesis is exactly the reverse-byte-identity boundary. -/
theorem reverse_word_iff (i : CanonicalDispatch.Input) (h : physicallyCanonical i.rows) :
    src i = Encoding.encodeCNF ((formulaEquiv _).symm i.F) ↔ i.rows.Sorted (· ≤ ·) := by
  let F := (formulaEquiv _).symm i.F
  have hs : (Encoding.cnfNumbers F).Sorted (· ≤ ·) := Finset.sort_sorted _ _
  constructor
  · intro he
    have e := congrArg SharpUpper.Canonical.parse he
    rw [show src i = source i.n i.rows from rfl,parse_source,parse_exact] at e
    have e' : i.rows = Encoding.cnfNumbers F := congrArg Prod.snd (Option.some.inj e)
    exact e' ▸ hs
  · intro hi
    have e' : i.rows = Encoding.cnfNumbers F :=
      List.eq_of_perm_of_sorted (reverse_rows_perm i h) hi hs
    rw [← word]
    change source i.n i.rows = source i.n (Encoding.cnfNumbers F)
    rw [e']

/-- Repeated clauses are permitted by the raw relation but not by
physical canonicality; distinct clauses can still be in nonlexicographic order. -/
theorem raw_order_distinction :
    physicallyCanonical [[1],[0]] ∧ ¬ ([[1],[0]] : Rows).Sorted (· ≤ ·) ∧
    ¬ physicallyCanonical [[],[]] := by
  constructor
  · refine ⟨by decide,?_⟩
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> simp
  · exact ⟨by decide,fun h => (by decide : ¬ ([[],[]] : Rows).Nodup) h.1⟩

end
end SharpETH.Crosswalk.Input

