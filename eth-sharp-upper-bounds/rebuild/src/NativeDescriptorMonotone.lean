import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange

namespace SharpETH.Compact.NativeDescriptorMonomials

theorem monotone_buckets {n J : Nat} (owner : Fin n → Fin J)
    (mono : Monotone owner) (keep : Fin n → Bool) :
    (List.finRange J).flatMap (fun h =>
      (List.finRange n).filter (fun v => decide (owner v=h) && keep v)) =
      (List.finRange n).filter keep := by
  have fr (k : Nat) : (List.finRange k).Sorted (· < ·) := by
    rw [List.Sorted,List.pairwise_iff_get]
    simp
  let bucket := fun h => (List.finRange n).filter (fun v => decide (owner v=h) && keep v)
  have all_ (hs : List (Fin J)) (h : hs.Sorted (· < ·)) :
      (hs.flatMap bucket).Sorted (· < ·) := by
    induction hs with
    | nil => exact List.Pairwise.nil
    | cons j js ih =>
      rw [List.flatMap_cons,List.Sorted,List.pairwise_append]
      have hh := List.pairwise_cons.mp h
      exact ⟨(fr n).filter _,ih hh.2,fun x hx y hy => by
        obtain ⟨k,hk,hy⟩ := List.mem_flatMap.mp hy
        have ex : owner x=j := by
          have H := (List.mem_filter.mp hx).2
          exact of_decide_eq_true ((Bool.and_eq_true_iff.mp H).1)
        have ey : owner y=k := by
          have H := (List.mem_filter.mp hy).2
          exact of_decide_eq_true ((Bool.and_eq_true_iff.mp H).1)
        by_contra! e
        have m := mono e
        rw [ey,ex] at m
        exact (not_le_of_gt (hh.1 k hk)) m⟩
  apply (all_ _ (fr J)).eq_of_mem_iff ((fr n).filter keep)
  intro v
  simp [bucket, List.mem_flatMap]

#print axioms monotone_buckets
end SharpETH.Compact.NativeDescriptorMonomials


