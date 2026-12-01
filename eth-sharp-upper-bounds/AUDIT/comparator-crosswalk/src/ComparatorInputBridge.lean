import ComparatorCNFSpec

/-! Canonical words and satisfying assignments for the pinned OpenAI comparator
and the public sharp file routine. This is a Lean 4.24 semantic bridge, not
a cross-version machine simulation. -/
namespace SharpETH.Crosswalk.Input
open OAI.Algorithms.SubexponentialSAT
open SharpETH.Fixed
open CodeNormalization CanonicalDispatch
open SharpUpper.Canonical
noncomputable section
variable {V : Type} [DecidableEq V]

/-- The change from a named polarity field to a pair is a genuine equivalence. -/
def literalEquiv (V : Type) : SAT.Literal V ≃ (V × Bool) where
  toFun l := (l.variable, l.positive)
  invFun l := ⟨l.1, l.2⟩
  left_inv l := by cases l; rfl
  right_inv l := by cases l; rfl

def clauseMap (C : SAT.Clause V) : Clause V := C.map (literalEquiv V).toEmbedding

omit [DecidableEq V] in
theorem clauseMap_injective : Function.Injective (clauseMap (V := V)) :=
  Finset.map_injective _

def formulaMap (F : SAT.CNF V) : Formula V := F.map ⟨clauseMap, clauseMap_injective⟩

omit [DecidableEq V] in
theorem formula_card (F : SAT.CNF V) : (formulaMap F).card = F.card := by
  simp [formulaMap]

theorem literal_code {n : Nat} (l : SAT.Literal (Fin n)) :
    encodePair (literalEquiv _ l) = Encoding.literalCode l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

theorem clause_codes {n : Nat} (C : SAT.Clause (Fin n)) :
    clauseCodes (clauseMap C) = Encoding.clauseNumbers C := by
  unfold clauseCodes Encoding.clauseNumbers
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hl
    exact Finset.mem_image.mpr ⟨v,hv,(literal_code v).symm⟩
  · intro hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨literalEquiv (Fin n) v, Finset.mem_map.mpr ⟨v,hv,rfl⟩,literal_code v⟩

theorem formula_codes {n : Nat} (F : SAT.CNF (Fin n)) :
    formulaCodes (formulaMap F) = Encoding.cnfNumbers F := by
  unfold formulaCodes Encoding.cnfNumbers
  congr 1
  ext row
  simp [formulaMap, clause_codes]

/-- The comparator's outer lexicographic order is a valid choice of our
physical order, with no extra promise on an official CNF. -/
theorem canonical {n : Nat} (F : SAT.CNF (Fin n)) :
    physicallyCanonical (Encoding.cnfNumbers F) := by
  rw [← formula_codes]; exact formulaCodes_physicallyCanonical _

theorem relates {n : Nat} (F : SAT.CNF (Fin n)) :
    entireCodeRelation n (Encoding.cnfNumbers F) (formulaMap F) := by
  rw [← formula_codes]; exact formulaCodes_relation _

def asInput {n : Nat} (F : SAT.CNF (Fin n)) : CanonicalDispatch.Input where
  n := n
  rows := Encoding.cnfNumbers F
  F := formulaMap F
  exactRows := relates F

theorem frame_eq (xs : List Bool) : SharpUpper.Canonical.frame xs = Encoding.frame xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => change true :: b :: SharpUpper.Canonical.frame xs = true :: b :: Encoding.frame xs
                    rw [ih]

theorem encodeList_eq {α : Type*} (a b : α → List Bool) (hab : ∀ x, a x = b x)
    (xs : List α) : SharpUpper.Canonical.encodeList a xs = Encoding.encodeList b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [SharpUpper.Canonical.encodeList, Encoding.encodeList, frame_eq, hab, ih]

theorem word {n : Nat} (F : SAT.CNF (Fin n)) :
    CanonicalDispatch.src (asInput F) = Encoding.encodeCNF F := by
  unfold CanonicalDispatch.src asInput SharpUpper.Canonical.source Encoding.encodeCNF Encoding.encodeCNFBody
  change Encoding.encodeNat n ++ _ = Encoding.encodeNat n ++ _
  apply congrArg (Encoding.encodeNat n ++ ·)
  exact encodeList_eq _ _ (fun r => encodeList_eq _ _ (fun _ => rfl) r) _

theorem word_length {n : Nat} (F : SAT.CNF (Fin n)) :
    (CanonicalDispatch.src (asInput F)).length = Encoding.formulaBitLength F :=
  congrArg List.length (word F)

theorem codes_length {n : Nat} (C : SAT.Clause (Fin n)) :
    (Encoding.clauseNumbers C).length = C.card := by
  rw [← clause_codes]
  simp [clauseCodes, Finset.card_image_of_injective _ encodePair_injective, clauseMap]

theorem row_count {n : Nat} (F : SAT.CNF (Fin n)) :
    (asInput F).rows.length = F.card := by
  change (Encoding.cnfNumbers F).length = _
  rw [← formula_codes]
  simp [formulaCodes, Finset.card_image_of_injective _ clauseCodes_injective,formula_card]

theorem width_iff {k n : Nat} (F : SAT.CNF (Fin n)) :
    widthOK k (asInput F) ↔ SAT.WidthAtMost k F := by
  change (∀ row ∈ (F.image Encoding.clauseNumbers).sort (· ≤ ·), row.length ≤ k) ↔ _
  simp [SAT.WidthAtMost, codes_length]

theorem size_eq {n : Nat} (F : SAT.CNF (Fin n)) : size (asInput F) = n + F.card + 1 := by
  change n + (asInput F).rows.length + 1 = _
  rw [row_count] 

omit [DecidableEq V] in
theorem sat_iff (F : SAT.CNF V) (a : V → Bool) :
    sourceOK (formulaMap F) a ↔ SAT.CNF.eval a F = true := by
  classical
  simp only [sourceOK, SAT.CNF.eval, SAT.Clause.eval, SAT.Literal.eval,
    decide_eq_true_eq, beq_iff_eq, Subtype.forall]
  constructor
  · intro h C hC
    obtain ⟨p,hp,hval⟩ := h (clauseMap C) (Finset.mem_map.mpr ⟨C,hC,rfl⟩)
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨l,hl,hval⟩
  · intro h C hC
    obtain ⟨K,hK,rfl⟩ := Finset.mem_map.mp hC
    obtain ⟨l,hl,hval⟩ := h K hK
    exact ⟨literalEquiv V l, Finset.mem_map.mpr ⟨l,hl,rfl⟩,hval⟩

theorem count_eq [Fintype V] (F : SAT.CNF V) :
    sourceCount (formulaMap F) = SAT.count F := by
  classical
  let e : {a : V → Bool // sourceOK (formulaMap F) a} ≃ ↥(SAT.satisfyingAssignments F) :=
    { toFun := fun a => ⟨a.val, by simpa [SAT.satisfyingAssignments] using (sat_iff F a.val).mp a.property⟩
      invFun := fun a => ⟨a.val, (sat_iff F a.val).mpr (by exact (Finset.mem_filter.mp a.property).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

theorem count_word {n : Nat} (F : SAT.CNF (Fin n)) :
    CanonicalDispatch.out (asInput F) = SharpETH.Output.countWord (SAT.count F) := by
  change SharpETH.Output.countWord (sourceCount (formulaMap F)) = _
  rw [count_eq]

theorem size_le_input_length {n : Nat} (F : SAT.CNF (Fin n)) :
    size (asInput F) ≤ Encoding.formulaBitLength F := by
  rw [← word_length]
  change n + (asInput F).rows.length + 1 ≤ (source n (asInput F).rows).length
  rw [source_length_exact]
  omega

end
end SharpETH.Crosswalk.Input

