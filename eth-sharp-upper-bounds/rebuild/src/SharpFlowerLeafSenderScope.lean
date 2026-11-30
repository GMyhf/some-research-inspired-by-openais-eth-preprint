import SharpFlowerLeafRenderer
import SharpFlowerCanonicalSourceWidth
import Paper7.MainSparseChoice

set_option autoImplicit false
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 Paper7.MainSparse CanonicalStreamExact CanonicalSource

private theorem normal_mem {k : ℕ} (x : Legal (k:=k)) (C : Finset (Fin (2*x.vars))) :
    C∈(normalized x.leafDecode).rows ↔ C∈x.rows :=
  (x.canonical.compact_roundtrip x.wide x.reduced).2 C

private theorem incidence_pred {n : ℕ} (C : Finset (Fin (2*n))) (l : Lit (Fin n)) :
    (Polarity.sourceName n l).val∈codes ⟨n,C⟩ ↔
      l∈transportClause (actualLitEquiv n) C := by
  let i := Polarity.sourceName n l
  change i.val∈codes ⟨n,C⟩ ↔ _
  rw [code_member]
  have eq : actualLitEquiv n (Polarity.swap n i)=l := by simp [i,Polarity.swap]
  constructor
  · intro h
    exact Finset.mem_map.mpr ⟨_,h,eq⟩
  · intro h
    obtain ⟨j,hj,e⟩:=Finset.mem_map.mp h
    have p := (actualLitEquiv n).injective (e.trans eq.symm)
    exact p ▸ hj

/-- Counts in the physically serialized source list, not just logical
finset occurrences. Uniqueness of the reverse normalizer is used. -/
theorem source_occurrence {k : ℕ} (x : Legal (k:=k)) (l : Lit (Fin x.vars)) :
    (((codesRows (normalized x.leafDecode)).filter
      (fun row=>decide ((Polarity.sourceName x.vars l).val∈row))).length)=occurrence x.form l := by
  classical
  let nf := normalized x.leafDecode
  let f := fun C : Finset (Fin (2*x.vars))=>transportClause (actualLitEquiv x.vars) C
  let p := fun C : Finset (Fin (2*x.vars))=>decide (l∈f C)
  have eq :
      (codesRows nf).filter (fun row=>decide ((Polarity.sourceName x.vars l).val∈row)) =
        (nf.rows.filter p).map (fun C=>codes ⟨x.vars,C⟩) := by
    unfold codesRows
    rw [List.filter_map]
    congr 1
    apply congrArg (fun r=>nf.rows.filter r)
    funext C
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,p,f,decide_eq_true_eq]
    exact incidence_pred C l
  rw [eq,List.length_map]
  have inj : Function.Injective f := by
    intro A B h
    exact Finset.map_injective _ h
  have nd : (nf.rows.filter p).Nodup :=
    (x.leafDecode.request.rawRows.semantic.1).filter _
  rw [←List.toFinset_card_of_nodup nd,←Finset.card_image_of_injective _ inj]
  congr 1
  ext C
  constructor
  · intro h
    obtain ⟨A,hA,e⟩:=Finset.mem_image.mp h
    have h' := List.mem_filter.mp (List.mem_toFinset.mp hA)
    have lit := of_decide_eq_true h'.2
    refine Finset.mem_filter.mpr ⟨?_,by simpa only [e] using lit⟩
    rw [←x.leafDecode_form,←e]
    exact (relabel_mem nf.rows A).mpr h'.1
  · intro h
    obtain ⟨hc,hl⟩:=Finset.mem_filter.mp h
    let A := C.map (actualLitEquiv x.vars).symm.toEmbedding
    have e : f A=C := clause_roundtrip C
    refine Finset.mem_image.mpr ⟨A,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,?_⟩),e⟩
    · apply (relabel_mem nf.rows A).mp
      rw [←x.leafDecode_form,←e] at hc
      exact hc
    · exact decide_eq_true (by simpa [p,e] using hl)

theorem every_source_width {k : ℕ} (x : Legal (k:=k)) :
    ∀ row∈codesRows (normalized x.leafDecode), row.Nodup ∧ row.length≤k := by
  intro row h
  obtain ⟨C,mem,rfl⟩:=List.mem_map.mp h
  exact ⟨codes_nodup _,(codes_width _).trans_le (x.wide _ ((normal_mem x C).mp mem))⟩

theorem terminal_source_occurrence {k : ℕ} (x : Legal (k:=k))
    (m : 2≤x.M) (positive : 0<k)
    (stop : ∀ c H, ¬violation x.form x.M c H) (v : Fin x.vars) :
    (((codesRows (normalized x.leafDecode)).filter (fun row=>
      decide ((Polarity.sourceName x.vars (v,false)).val∈row))).length) +
    (((codesRows (normalized x.leafDecode)).filter (fun row=>
      decide ((Polarity.sourceName x.vars (v,true)).val∈row))).length) ≤ 4*x.M^(k-1) := by
  rw [source_occurrence,source_occurrence]
  have no : pick x.form x.M=none := by
    cases h:pick x.form x.M with
    | none=>rfl
    | some q=>exact False.elim (stop _ _ (pick_optimal _ (by omega) _ h).valid)
  have width : ∀ C∈x.form,C.card≤k := by
    intro C hc
    let A := C.map (actualLitEquiv x.vars).symm.toEmbedding
    have e : transportClause (actualLitEquiv x.vars) A=C := clause_roundtrip _
    have h : A∈x.rows := (relabel_mem x.rows A).mp (e.symm ▸ hc)
    rw [←e,transportClause,Finset.card_map]
    exact x.wide _ h
  exact leaf_variable _ _ _ m positive width no v

#print axioms source_occurrence
#print axioms every_source_width
#print axioms terminal_source_occurrence
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer


