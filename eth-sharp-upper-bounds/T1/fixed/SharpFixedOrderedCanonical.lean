import SharpFixedCodeRoundtrip
import Mathlib.Data.Finset.Sort
namespace SharpETH.Fixed.CodeNormalization
open SharpUpper.Canonical

def clauseCodes {n : Nat} (C : Clause (Fin n)) : List Nat :=
  (C.image encodePair).sort (· ≤ ·)

def physicallyCanonical (rows : Rows) : Prop :=
  rows.Nodup ∧ ∀ r ∈ rows, r = r.toFinset.sort (· ≤ ·)

theorem codes_finset {n : Nat} {C : Clause (Fin n)} {r : List Nat}
    (h : rowCodes r C) : r.toFinset = C.image encodePair := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_image]
  exact h x

theorem row_eq_clauseCodes {n : Nat} {C : Clause (Fin n)} {r : List Nat}
    (hs : r = r.toFinset.sort (· ≤ ·)) (h : rowCodes r C) : r = clauseCodes C :=
  hs.trans (congrArg (fun s : Finset Nat => s.sort (· ≤ ·)) (codes_finset h))

theorem encodePair_injective {n : Nat} : Function.Injective (encodePair (n:=n)) := by
  intro a b h
  have ha := decode_encode_pair a (encode_pair_legal a)
  have hb := decode_encode_pair b (encode_pair_legal b)
  exact ha.symm.trans (by simpa only [h] using hb)

theorem clauseCodes_injective {n : Nat} : Function.Injective (clauseCodes (n:=n)) := by
  intro C D h
  apply Finset.image_injective encodePair_injective
  simpa [clauseCodes] using congrArg List.toFinset h

def rowTyped {n : Nat} {rows : Rows} {F : Formula (Fin n)}
    (r : entireCodeRelation n rows F) (x : {y // y ∈ rows}) : F :=
  ⟨decodeRow n x.val (relation_legal n rows F r x.val x.property), by
    obtain ⟨C,hC,eq⟩ := r.1 x.val x.property
    rw [row_relation_decode n x.val C _ eq]
    exact hC⟩

def orderedClauses {n : Nat} {rows : Rows} {F : Formula (Fin n)}
    (r : entireCodeRelation n rows F) : List F :=
  rows.attach.map (rowTyped r)

theorem rowTyped_codes {n : Nat} {rows : Rows} {F : Formula (Fin n)}
    (r : entireCodeRelation n rows F) (canonical : physicallyCanonical rows)
    (x : {y // y ∈ rows}) : clauseCodes (rowTyped r x).val = x.val := by
  obtain ⟨C,_,eq⟩ := r.1 x.val x.property
  rw [show (rowTyped r x).val = C from row_relation_decode n x.val C (relation_legal n rows F r x.val x.property) eq]
  exact (row_eq_clauseCodes (canonical.2 x.val x.property) eq).symm

theorem ordered_reencodes {n : Nat} {rows : Rows} {F : Formula (Fin n)}
    (r : entireCodeRelation n rows F) (canonical : physicallyCanonical rows) :
    (orderedClauses r).map (fun C=>clauseCodes C.val) = rows := by
  rw [orderedClauses,List.map_map]
  calc
    rows.attach.map ((fun (C : F) => clauseCodes C.val) ∘ rowTyped r) =
        rows.attach.map Subtype.val := by
      apply List.map_congr_left
      intro x _
      exact rowTyped_codes r canonical x
    _ = rows := by simp

theorem ordered_complete {n : Nat} {rows : Rows} {F : Formula (Fin n)}
    (r : entireCodeRelation n rows F) : ∀ C : F, C ∈ orderedClauses r := by
  intro C
  obtain ⟨x,hx,eq⟩ := r.2 C.val C.property
  apply List.mem_map.mpr
  refine ⟨⟨x,hx⟩,by simp,Subtype.ext ?_⟩
  exact row_relation_decode n x C.val (relation_legal n rows F r x hx) eq

/-- The unique enumeration reencoding distinct, canonical rows in their
physical order. Duplicated rows require a separate normalization. -/
theorem relation_to_ordered_clauses {n : Nat} {rows : Rows} {F : Formula (Fin n)}
    (r : entireCodeRelation n rows F) (canonical : physicallyCanonical rows) :
    (orderedClauses r).Nodup ∧
    (∀ C : F, C ∈ orderedClauses r) ∧
    (orderedClauses r).length = rows.length ∧
    (orderedClauses r).map (fun C=>clauseCodes C.val) = rows ∧
    (∀ cs : List F, cs.map (fun C=>clauseCodes C.val) = rows → cs = orderedClauses r) := by
  have recode := ordered_reencodes r canonical
  have hinj : Function.Injective (fun C : F => clauseCodes C.val) :=
    fun a b h => Subtype.ext (clauseCodes_injective h)
  refine ⟨?_, ordered_complete r, by simp [orderedClauses], recode, ?_⟩
  · have hn : ((orderedClauses r).map (fun C=>clauseCodes C.val)).Nodup := by
      rw [recode]
      exact canonical.1
    exact List.Nodup.of_map _ hn
  · intro cs eq
    exact (List.map_injective_iff.mpr hinj) (eq.trans recode.symm)

def formulaCodes {n : Nat} (F : Formula (Fin n)) : Rows :=
  (F.image clauseCodes).sort (· ≤ ·)

theorem formulaCodes_physicallyCanonical {n : Nat} (F : Formula (Fin n)) :
    physicallyCanonical (formulaCodes F) := by
  refine ⟨by simp [formulaCodes],?_⟩
  intro r hr
  have hm : r ∈ F.image clauseCodes := by simpa [formulaCodes] using hr
  obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hm
  simp [clauseCodes]

theorem formulaCodes_relation {n : Nat} (F : Formula (Fin n)) :
    entireCodeRelation n (formulaCodes F) F := by
  have h (C : Clause (Fin n)) : rowCodes (clauseCodes C) C := by
    intro x
    simp only [clauseCodes,Finset.mem_sort,Finset.mem_image]
  constructor
  · intro r hr
    have hm : r ∈ F.image clauseCodes := by simpa [formulaCodes] using hr
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨C,hC,h C⟩
  · intro C hC
    refine ⟨clauseCodes C,?_,h C⟩
    simpa [formulaCodes] using Finset.mem_image.mpr ⟨C,hC,rfl⟩

#print axioms relation_to_ordered_clauses
#print axioms formulaCodes_physicallyCanonical
#print axioms formulaCodes_relation
end SharpETH.Fixed.CodeNormalization

