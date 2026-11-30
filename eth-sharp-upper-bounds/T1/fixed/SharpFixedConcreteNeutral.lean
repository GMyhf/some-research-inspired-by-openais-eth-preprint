import SharpFixedIncidenceBank
namespace SharpETH.Fixed.Concrete
open Incidence

def appendNeutral (f : Fin E → Fin V) (n : ℕ) : Fin (E+n) → Fin (V+n) :=
  Fin.addCases (fun i=>Fin.castAdd n (f i)) (Fin.natAdd V)

theorem finrange_append (E n : ℕ) :
    List.finRange (E+n) =
      ((List.finRange E).map (Fin.castAdd n)) ++ ((List.finRange n).map (Fin.natAdd E)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    apply Fin.ext
    have ir : i < E+n := by simpa using hi
    simp only [List.getElem_finRange]
    by_cases h : i<E
    · have hl : i < ((List.finRange E).map (Fin.castAdd n)).length := by simpa using h
      simp [List.getElem_append_left hl,List.getElem_finRange]
    · have hl : ((List.finRange E).map (Fin.castAdd n)).length ≤ i := by simpa using Nat.le_of_not_gt h
      simp only [List.getElem_append_right hl,List.getElem_map,
        List.length_map,List.length_finRange,List.getElem_finRange,Fin.coe_natAdd]
      change i = E+(i-E)
      omega

theorem neutral_preserves_old_arity (f : Fin E → Fin V) (n : ℕ)
    (v : Fin V) (a : Fin (E+n)→Bool) :
    (localWord (appendNeutral f n) (Fin.castAdd n v) a).length =
      (localWord f v (fun i=>a (Fin.castAdd n i))).length := by
  unfold localWord
  rw [List.length_map,List.length_map,finrange_append,List.filter_append,
    List.length_append,List.filter_map,List.filter_map,List.length_map,List.length_map]
  have ff (e : Fin E) : decide (appendNeutral f n (Fin.castAdd n e)=Fin.castAdd n v) =
      decide (f e=v) := by simp [appendNeutral]
  have no (e : Fin n) : decide (appendNeutral f n (Fin.natAdd E e)=Fin.castAdd n v) = false := by
    simp only [appendNeutral, Fin.addCases_right]
    apply decide_eq_false
    intro h
    have := v.isLt
    have ev := congrArg (fun j : Fin (V+n)=>j.val) h
    simp at ev
    omega
  simp [Function.comp_def,ff,no]

theorem neutral_has_unary_arity (f : Fin E → Fin V) (n : ℕ)
    (v : Fin n) (a : Fin (E+n)→Bool) :
    (localWord (appendNeutral f n) (Fin.natAdd V v) a).length = 1 := by
  unfold localWord
  rw [List.length_map,finrange_append,List.filter_append,List.length_append,
    List.filter_map,List.filter_map,List.length_map,List.length_map]
  have ff (e : Fin n) : decide (appendNeutral f n (Fin.natAdd E e)=Fin.natAdd V v) =
      decide (e=v) := by simp [appendNeutral]
  have no (e : Fin E) : decide (appendNeutral f n (Fin.castAdd n e)=Fin.natAdd V v) = false := by
    simp only [appendNeutral, Fin.addCases_left]
    apply decide_eq_false
    intro h
    have ht := (f e).isLt
    have ev := congrArg (fun j : Fin (V+n)=>j.val) h
    simp at ev
    omega
  have cmp : (fun e : Fin n => decide (e=v)) = (fun e => e==v) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [Function.comp_def,no,ff,List.filter_false,List.length_nil,Nat.zero_add,cmp,
    ←List.countP_eq_length_filter,←List.count_eq_countP,List.count_finRange]

#print axioms finrange_append
#print axioms neutral_preserves_old_arity
#print axioms neutral_has_unary_arity
end SharpETH.Fixed.Concrete


