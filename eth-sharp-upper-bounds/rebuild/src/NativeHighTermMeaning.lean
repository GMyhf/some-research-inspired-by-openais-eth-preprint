import NativeHighTerm
import HighSubstitute

namespace SharpETH.Compact.NativeHighTerm
open Paper7 NativeDfsControl.Files

def mask {n : Nat} (T : Finset (Fin n)) := List.ofFn (fun v=>decide (v∈T))

structure Term where
  n : Nat
  T : Finset (Fin n)
  F : Finset (Fin n)
  S : Finset (Fin n)

def Term.job (a : Term) : Job :=
  ⟨mask a.T,mask a.F,mask a.S,by simp [mask],by simp [mask]⟩

def Term.out (a : Term) := decide (¬Disjoint a.S a.F)::mask (a.S\a.T)

private theorem zipFn {n : Nat} (f : Bool→Bool→Bool) (x y : Fin n→Bool) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i=>f (x i) (y i)) := by
  apply List.ext_getElem
  · simp
  · intro i h _
    simp only [List.getElem_zipWith,List.getElem_ofFn]

theorem bit_semantics (a : Term) : a.job.output=a.out := by
  unfold Term.job Job.output Term.out mask
  simp only [zipFn]
  congr 1
  · rw [Bool.eq_iff_iff,List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨_,mem,b⟩ h
      obtain ⟨v,hv⟩ := List.mem_ofFn.mp mem
      have p : (decide (v∈a.F) && decide (v∈a.S)) = true := hv.trans b
      exact Finset.disjoint_left.mp h (of_decide_eq_true (Bool.and_eq_true_iff.mp p).2)
        (of_decide_eq_true (Bool.and_eq_true_iff.mp p).1)
    · intro h
      classical
      by_contra q
      apply h
      apply Finset.disjoint_left.mpr
      intro v vs vf
      apply q
      exact ⟨true,List.mem_ofFn.mpr ⟨v,by simp [vf,vs]⟩,rfl⟩
  · apply congrArg List.ofFn
    funext v
    by_cases ht : v∈a.T <;> by_cases hs : v∈a.S <;> simp [Finset.mem_sdiff,ht,hs]

theorem exact_term : Computes (fun a : Term=>a.job.source) Term.out :=
  (computes_term.reindex Term.job).congr bit_semantics

#print axioms bit_semantics
#print axioms exact_term
end SharpETH.Compact.NativeHighTerm


