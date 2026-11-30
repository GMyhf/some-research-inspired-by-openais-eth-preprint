import Paper7.NormalBarrierPoissonBuckets

/-! The independent point-count construction has precisely the source's
Poisson(1) bucket law; conditional marks are the original independent
uniform suffix samples, with multiplicities preserved. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset
open scoped BigOperators NNReal Classical

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

theorem bucket_total (n : ℕ) :
    (∑m∈piAntidiag (univ : Finset S) n,joint (suffixRate S) m)=mass 1 n := by
  rw [total_law,suffix_rate]

theorem bucket_marks (n : ℕ) (m : S→ℕ) (total : ∑s,m s=n) :
    joint (suffixRate S) m/mass 1 n=
      ((univ.filter (fun x : Fin n→S=>histogram x=index m)).card:ℝ)/(Fintype.card S:ℝ)^n := by
  have positive : 0<suffixRate S := by
    unfold suffixRate
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  simpa only [total_law,suffix_rate] using conditioned_histogram (suffixRate S) positive n m total

#print axioms bucket_total
#print axioms bucket_marks

end Paper7.NormalBarrier.WitnessPoisson
end
