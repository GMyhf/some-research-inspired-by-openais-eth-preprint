import LabeledClause
import SharpFixedIncidenceFilter

namespace SharpETH.Fixed.Concrete
local instance {n : ℕ} (F : Formula (Fin n)) : BEq (Wire F) := instBEqOfDecidableEq

open scoped Classical

variable {n : ℕ}

def clauseWires {F : Formula (Fin n)} (C : F) : List (Wire F) :=
  (variableOrder C.val).attach.map
    (fun u => .inl ⟨C,⟨u.val,(mem_variableOrder C.val u.val).mp u.property⟩⟩)

theorem clauseWires_nodup {F : Formula (Fin n)} (C : F) :
    (clauseWires C).Nodup := by
  apply (List.nodup_attach.mpr (variableOrder_nodup _)).map
  intro u v h
  injection h with h
  exact Subtype.ext (congrArg (fun p : External F => p.2.val) h)

theorem clauseWires_member {F : Formula (Fin n)} (C : F) (w : Wire F) :
    w ∈ clauseWires C ↔ ∃ p : External F, p.1=C ∧ w=.inl p := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,rfl,rfl⟩
  · rintro ⟨⟨D,u⟩,h,rfl⟩
    change D=C at h
    subst D
    exact List.mem_map.mpr ⟨⟨u.val,(mem_variableOrder C.val u.val).mpr u.property⟩,by simp,rfl⟩

theorem clauseWires_degree {F : Formula (Fin n)} (C : F) (k : ℕ) (hk : C.val.card≤k) :
    (clauseWires C).length≤k := by
  simpa only [clauseWires,List.length_map,List.length_attach,variableOrder_length] using
    (Finset.card_image_le.trans hk : (scope C.val).card≤k)

theorem scan_nodup {F : Formula (Fin n)} (v : Fin n) (cs : List F) (hd : cs.Nodup) :
    (scanExternal F v cs).Nodup := by
  exact (scanCopies_nodup hd).map (fun _ _ h=>Subtype.ext (Sum.inl.inj h))

theorem internal_nodup {F : Formula (Fin n)} (v : Fin n) :
    (internalList F v).Nodup := by
  unfold internalList
  apply List.nodup_ofFn.mpr
  intro a b h
  have e := Sum.inr.inj h
  exact Fin.ext (by cases e; rfl)

theorem count_if_mem [DecidableEq W] (l : List W) (nd : l.Nodup) (w : W) :
    l.count w = if w ∈ l then 1 else 0 := by
  by_cases h : w ∈ l
  · simpa only [if_pos h] using List.count_eq_one_of_mem nd h
  · simpa only [if_neg h] using List.count_eq_zero_of_not_mem h

theorem flat_count_focus [DecidableEq W] (f : A→List W) (w : W) (a : A)
    (l : List A) (nd : l.Nodup) (inside : a∈l)
    (rest : ∀ j, j ≠ a → (f j).count w=0) :
    (l.flatMap f).count w=(f a).count w := by
  have zero (xs : List A) (h : a∉xs) : (xs.flatMap f).count w=0 := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      simp only [List.mem_cons,not_or] at h
      rw [List.flatMap_cons,List.count_append,rest j (Ne.symm h.1),ih h.2]
  induction l with
  | nil => simp at inside
  | cons j l ih =>
    have h := List.nodup_cons.mp nd
    rcases List.mem_cons.mp inside with rfl | hi
    · rw [List.flatMap_cons,List.count_append,zero l h.1,Nat.add_zero]
    · have ne : j ≠ a := fun e=>h.1 (e.symm ▸ hi)
      rw [List.flatMap_cons,List.count_append,rest j ne,ih h.2 hi,Nat.zero_add]

theorem flat_count_null [DecidableEq W] (f : A→List W) (w : W) (l : List A)
    (none : ∀ j, (f j).count w=0) : (l.flatMap f).count w=0 := by
  induction l with
  | nil => rfl
  | cons j tl ih => rw [List.flatMap_cons,List.count_append,none,ih]

def concreteChain {F : Formula (Fin n)} (cs : List F) (v : Fin n) : List (List (Wire F)) :=
  chainScopes (scanExternal F v cs) (internalList F v)

theorem concrete_chain_count {F : Formula (Fin n)} (cs : List F) (v : Fin n) (w : Wire F)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) :
    ((concreteChain cs v).flatten).count w =
      (if w∈externalList F v then 1 else 0)+2*(if w∈internalList F v then 1 else 0) := by
  have h : (internalList F v).length = (scanExternal F v cs).length-3 := by
    simp only [internalList,List.length_ofFn,scanExternal,List.length_map]
    rw [scanCopies_card hd hc]
  rw [concreteChain,chain_port_multiplicities _ _ h]
  rw [count_if_mem _ (scan_nodup _ _ hd),count_if_mem _ (internal_nodup v)]
  have hmem := scan_external_iff (v := v) w hc
  by_cases hm : w ∈ externalList F v
  · simp only [if_pos hm,if_pos (hmem.mpr hm)]
  · simp only [if_neg hm,if_neg (fun h=>hm (hmem.mp h))]

theorem concrete_chain_degree {F : Formula (Fin n)} (cs : List F) (v : Fin n)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (row : List (Wire F)) (hr : row∈concreteChain cs v) :
    row.length≤3 := by
  have h : (internalList F v).length = (scanExternal F v cs).length-3 := by
    simp only [internalList,List.length_ofFn,scanExternal,List.length_map]
    rw [scanCopies_card hd hc]
  exact chain_degree _ _ h row hr

def emittedRows {F : Formula (Fin n)} (cs : List F) : List (List (Wire F)) :=
  (cs.map clauseWires) ++ (List.finRange n).flatMap (concreteChain cs)

theorem emitted_row_degree {F : Formula (Fin n)} (cs : List F) (k : ℕ)
    (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hk : ∀ C : F, C.val.card≤k)
    (s : List (Wire F)) (hs : s∈emittedRows cs) : s.length≤max k 3 := by
  rcases List.mem_append.mp hs with hm|hm
  · obtain ⟨C,_,rfl⟩ := List.mem_map.mp hm
    exact (clauseWires_degree C k (hk C)).trans (Nat.le_max_left ..)
  · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hm
    exact (concrete_chain_degree cs v hd hc s hv).trans (Nat.le_max_right ..)

#print axioms clauseWires_nodup
#print axioms clauseWires_member
#print axioms clauseWires_degree
#print axioms scan_nodup
#print axioms internal_nodup
#print axioms concrete_chain_count
#print axioms emitted_row_degree
end SharpETH.Fixed.Concrete




