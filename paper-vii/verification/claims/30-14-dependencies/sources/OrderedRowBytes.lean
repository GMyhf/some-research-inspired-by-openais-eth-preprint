import Std

/-! Generic list algebra for the exact ordinal edge ABI. No permutation
is permitted at this layer: the pointwise row correspondence is indexed by
the same numeric address on the two sides. -/
namespace Paper7.DiagonalFrontend.OrderedRowBytes

theorem ofFn_as_finiteRange {A : Type} {k : Nat} (x : Fin k→A) :
    List.ofFn x=(List.finRange k).map x := by
  apply List.ext_getElem
  · simp
  · intro i a b
    rw [List.getElem_ofFn,List.getElem_map,List.getElem_finRange]
    rfl

theorem finiteRange_values (k : Nat) :
    (List.finRange k).map Fin.val=List.range k := by
  apply List.ext_getElem
  · simp
  · intro i a b
    rw [List.getElem_map,List.getElem_finRange,List.getElem_range]
    rfl

theorem same_index {A B : Type} {k : Nat} (x : Fin k→A) (emit : A→List B)
    (f : Nat→List B) (h : ∀ i : Fin k, emit (x i)=f i.val) :
    (List.ofFn x).flatMap emit=(List.range k).flatMap f := by
  rw [ofFn_as_finiteRange,← finiteRange_values k,List.flatMap_map,List.flatMap_map]
  congr 1
  funext i
  exact h i

#print axioms same_index
end Paper7.DiagonalFrontend.OrderedRowBytes
