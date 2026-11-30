import SharpFlowerCanonicalSourceSem
import Mathlib.Data.List.FinRange

set_option autoImplicit false
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalSource
open Paper7 Paper7.MainSparse

private def pairCodes (x : UnitsRequest) (i : Fin x.vars) : List ℕ :=
  (if oddLit i∈x.H then [(evenLit i).val] else [])++
    (if evenLit i∈x.H then [(oddLit i).val] else [])

private theorem pair_index (x : UnitsRequest) (i : Fin x.vars) (c : ℕ)
    (mem : c∈pairCodes x i) : c/2=i.val := by
  change c∈_++_ at mem
  rcases List.mem_append.mp mem with m|m
  · by_cases h:oddLit i∈x.H
    · have e : c=(evenLit i).val := by simpa only [if_pos h,List.mem_singleton] using m
      rw [e]
      change (i.val+i.val)/2=i.val
      omega
    · simp only [if_neg h,List.not_mem_nil] at m
  · by_cases h:evenLit i∈x.H
    · have e : c=(oddLit i).val := by simpa only [if_pos h,List.mem_singleton] using m
      rw [e]
      change (i.val+i.val+1)/2=i.val
      omega
    · simp only [if_neg h,List.not_mem_nil] at m

theorem codes_nodup (x : UnitsRequest) : (codes x).Nodup := by
  change ((List.finRange x.vars).flatMap (pairCodes x)).Nodup
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    have a : (evenLit i).val≠(oddLit i).val := by change i.val+i.val≠i.val+i.val+1;omega
    by_cases h:oddLit i∈x.H <;> by_cases h':evenLit i∈x.H <;> simp [pairCodes,h,h',a]
  · have no : (List.finRange x.vars).Nodup := List.nodup_finRange _
    exact no.imp (fun {i j} h c hi hj=>h (Fin.ext ((pair_index x i c hi).symm.trans (pair_index x j c hj))))

/-- Width is preserved exactly when a native mask is emitted as a canonical
sender literal list, not merely by a loose linear bound. -/
theorem codes_width (x : UnitsRequest) : (codes x).length=x.H.card := by
  classical
  have h : ((typedCodes x).map Fin.val).Nodup := by rw [typed_vals];exact codes_nodup x
  have typed : (typedCodes x).Nodup := List.Nodup.of_map _ h
  have dec : ((typedCodes x).map (Polarity.sourceName x.vars).symm).Nodup :=
    typed.map (Polarity.sourceName x.vars).symm.injective
  have size : (((typedCodes x).map (Polarity.sourceName x.vars).symm).toFinset).card =
      (codes x).length := by
    rw [List.toFinset_card_of_nodup dec,List.length_map,←typed_vals,List.length_map]
  change (clause x).card=(codes x).length at size
  rw [semantics,transportClause,Finset.card_map] at size
  exact size.symm

#print axioms codes_nodup
#print axioms codes_width
end ETHSharpOuter.SparseDfs.Flower.CanonicalSource

