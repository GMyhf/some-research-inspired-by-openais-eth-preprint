import SharpFixedConcreteRows

namespace SharpETH.Fixed.Concrete
local instance {n : ℕ} (F : Formula (Fin n)) : BEq (Wire F) := instBEqOfDecidableEq

open scoped Classical
variable {n : ℕ}

theorem flatten_nested (l : List A) (f : A → List (List B)) :
    (l.flatMap f).flatten=l.flatMap (fun i=>(f i).flatten) := by
  induction l with
  | nil => rfl
  | cons j tl ih => rw [List.flatMap_cons,List.flatten_append,ih,List.flatMap_cons]

theorem clause_external_count {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (p : External F) :
    (cs.flatMap clauseWires).count (.inl p)=1 := by
  rw [flat_count_focus clauseWires _ p.1 cs hd (hc p.1)]
  · exact List.count_eq_one_of_mem (clauseWires_nodup _) ((clauseWires_member ..).mpr ⟨p,rfl,rfl⟩)
  · intro C hC
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨q,hq,he⟩ := (clauseWires_member ..).mp h
    exact hC (hq ▸ congrArg (fun p : External F=>p.1) (Sum.inl.inj he).symm)

theorem clause_internal_count {F : Formula (Fin n)} (cs : List F) (v : Fin n)
    (j : Fin (LinkCount F v)) : (cs.flatMap clauseWires).count (.inr ⟨v,j⟩)=0 := by
  apply flat_count_null
  intro C
  apply List.count_eq_zero_of_not_mem
  intro h
  obtain ⟨p,_,hp⟩ := (clauseWires_member ..).mp h
  cases hp

theorem chain_external_global {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (p : External F) :
    ((List.finRange n).flatMap (fun v=>(concreteChain cs v).flatten)).count (.inl p)=1 := by
  rw [flat_count_focus _ _ (extName p) _ (List.nodup_finRange n) (List.mem_finRange _)]
  · rw [concrete_chain_count cs _ _ hd hc]
    have he : (.inl p : Wire F) ∈ externalList F (extName p) :=
      (external_list_iff ..).mpr ⟨p,rfl,rfl⟩
    have hi : (.inl p : Wire F) ∉ internalList F (extName p) := by
      intro h; obtain ⟨j,heq⟩ := (internal_list_iff ..).mp h
      cases heq
    simp [he,hi]
  · intro v hv
    rw [concrete_chain_count cs _ _ hd hc]
    have he : (.inl p : Wire F) ∉ externalList F v := by
      intro h
      obtain ⟨q,hq,heq⟩ := (external_list_iff ..).mp h
      have pq := Sum.inl.inj heq
      exact hv (hq.symm.trans (congrArg extName pq.symm))
    have hi : (.inl p : Wire F) ∉ internalList F v := by
      intro h; obtain ⟨j,heq⟩ := (internal_list_iff ..).mp h
      cases heq
    simp [he,hi]

theorem chain_internal_global {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (u : Fin n) (j : Fin (LinkCount F u)) :
    ((List.finRange n).flatMap (fun v=>(concreteChain cs v).flatten)).count (.inr ⟨u,j⟩)=2 := by
  rw [flat_count_focus _ _ u _ (List.nodup_finRange n) (List.mem_finRange _)]
  · rw [concrete_chain_count cs _ _ hd hc]
    have he : (.inr ⟨u,j⟩ : Wire F) ∉ externalList F u := by
      intro h; obtain ⟨q,_,heq⟩ := (external_list_iff ..).mp h
      cases heq
    have hi : (.inr ⟨u,j⟩ : Wire F) ∈ internalList F u := (internal_list_iff ..).mpr ⟨j,rfl⟩
    simp [he,hi]
  · intro v hv
    rw [concrete_chain_count cs _ _ hd hc]
    have he : (.inr ⟨u,j⟩ : Wire F) ∉ externalList F v := by
      intro h; obtain ⟨q,_,heq⟩ := (external_list_iff ..).mp h
      cases heq
    have hi : (.inr ⟨u,j⟩ : Wire F) ∉ internalList F v := by
      intro h; obtain ⟨z,heq⟩ := (internal_list_iff ..).mp h
      exact hv (congrArg Sigma.fst (Sum.inr.inj heq)).symm
    simp [he,hi]

theorem emitted_exactly_two {F : Formula (Fin n)} (cs : List F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (w : Wire F) :
    (emittedRows cs).flatten.count w=2 := by
  unfold emittedRows
  rw [List.flatten_append,flatten_nested,List.count_append]
  have eq : (cs.map clauseWires).flatten = cs.flatMap clauseWires := rfl
  rw [eq]
  rcases w with p|⟨u,j⟩
  · rw [clause_external_count cs hd hc p,chain_external_global cs hd hc p]
  · rw [clause_internal_count cs u j,chain_internal_global cs hd hc u j]

#print axioms flatten_nested
#print axioms clause_external_count
#print axioms clause_internal_count
#print axioms chain_external_global
#print axioms chain_internal_global
#print axioms emitted_exactly_two
end SharpETH.Fixed.Concrete


