import NativeBlockGroup

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBlockGroup

def flagAt {side : Bool} (g : Group side) (i : Nat) :=
  if h : i<g.n then [good g ⟨i,h⟩] else []

def wordAt {side : Bool} (g : Group side) (i : Nat) :=
  if h : i<g.n then tail g ⟨i,h⟩ else []

theorem contents_linear {side : Bool} (g : Group side) (j : Nat) :
    contents g j=((List.range j).flatMap (flagAt g),(List.range j).flatMap (wordAt g)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [contents,ih,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    unfold flagAt wordAt
    by_cases h : j<g.n
    · simp only [dif_pos h]
    · simp only [dif_neg h,List.append_nil]

theorem contents_native_order {side : Bool} (g : Group side) :
    contents g g.n = ((List.finRange g.n).map (good g),(List.finRange g.n).flatMap (tail g)) := by
  simp only [contents_linear,← List.map_coe_finRange,List.flatMap_map]
  apply Prod.ext
  · rw [List.map_eq_flatMap]
    apply List.flatMap_congr
    intro i _
    simp only [flagAt,dif_pos i.isLt]
  · apply List.flatMap_congr
    intro i _
    simp only [wordAt,dif_pos i.isLt]

theorem exact_valid_payload {side : Bool} (g : Group side) (h : ∀ i, good g i=true) :
    g.result=true::(List.finRange g.n).flatMap (tail g) := by
  have no : ¬false ∈ (List.finRange g.n).map (good g) := by
    intro b
    obtain ⟨i,_,k⟩ := List.mem_map.mp b
    rw [h i] at k
    contradiction
  unfold Group.result
  rw [contents_native_order]
  simp only [if_neg no]

#print axioms contents_linear
#print axioms contents_native_order
#print axioms exact_valid_payload
end SharpETH.Compact.NativeBlockGroup

