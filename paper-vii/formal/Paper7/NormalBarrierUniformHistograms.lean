import Paper7.NormalBarrierPoissonConditioning

/-! Finite histogram grouping for the original ordered iid sample.
The conditional-event identity precedes every probability bound. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset
open scoped BigOperators NNReal Classical

variable {J : Type} [Fintype J] [DecidableEq J]

def boundedHistogram {n : ℕ} (x : Fin n→J) : J→Fin (n+1) := fun j=>⟨histogram x j,by
  have h:=single_le_sum (f:=histogram x) (fun i _=>Nat.zero_le (histogram x i)) (mem_univ j)
  rw [histogram_sum] at h
  exact Nat.lt_succ_of_le h⟩

omit [DecidableEq J] in
theorem bounded_total {n : ℕ} (x : Fin n→J) : (∑j,(boundedHistogram x j).val)=n := histogram_sum x

omit [DecidableEq J] in
theorem bounded_iff {n : ℕ} (x : Fin n→J) (m : J→Fin (n+1)) :
    boundedHistogram x=m ↔ histogram x=index (fun j=>(m j).val) := by
  constructor
  · intro h
    ext j
    exact congrArg Fin.val (congrFun h j)
  · intro h
    funext j
    apply Fin.ext
    exact congrArg (fun d : J→₀ℕ=>d j) h

theorem bounded_count {n : ℕ} (m : J→Fin (n+1)) :
    (univ.filter (fun x : Fin n→J=>boundedHistogram x=m)).card=
      if ∑j,(m j).val=n then Nat.multinomial univ (fun j=>(m j).val) else 0 := by
  simp only [bounded_iff]
  exact histogram_count n _

theorem sample_sum (n : ℕ) (F : (J→Fin (n+1))→ℝ) :
    (∑x : Fin n→J,F (boundedHistogram x))=
      ∑m : J→Fin (n+1),
        (if ∑j,(m j).val=n then (Nat.multinomial univ (fun j=>(m j).val):ℝ) else 0)*F m := by
  calc
    _ =∑x : Fin n→J,∑m : J→Fin (n+1),if boundedHistogram x=m then F m else 0 := by simp
    _ =∑m : J→Fin (n+1),∑x : Fin n→J,if boundedHistogram x=m then F m else 0 := sum_comm
    _ =_ := by
      apply sum_congr rfl
      intro m _
      rw [←sum_filter]
      simp only [sum_const,nsmul_eq_mul,bounded_count,Nat.cast_ite,Nat.cast_zero]

def uniformMean (n : ℕ) (F : (J→Fin (n+1))→ℝ) : ℝ :=
  (∑x : Fin n→J,F (boundedHistogram x))/(Fintype.card J:ℝ)^n

theorem conditional_event [Nonempty J] (r : ℝ≥0) (n : ℕ) (F : (J→Fin (n+1))→ℝ) :
    mass ((Fintype.card J:ℝ≥0)*r) n*uniformMean n F=
      ∑m : J→Fin (n+1),if ∑j,(m j).val=n then joint r (fun j=>(m j).val)*F m else 0 := by
  rw [uniformMean,sample_sum,sum_div,mul_sum]
  apply sum_congr rfl
  intro m _
  by_cases total : ∑j,(m j).val=n
  · rw [if_pos total,if_pos total,conditional_density r n _ total]
    ring
  · simp only [if_neg total,zero_mul,zero_div,mul_zero]

theorem conditional_event_le [Nonempty J] (r : ℝ≥0) (n : ℕ) (F : (J→Fin (n+1))→ℝ)
    (positive : ∀m,0≤F m) :
    mass ((Fintype.card J:ℝ≥0)*r) n*uniformMean n F≤
      ∑m : J→Fin (n+1),joint r (fun j=>(m j).val)*F m := by
  rw [conditional_event]
  apply sum_le_sum
  intro m _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (joint_nonnegative r _) (positive m)

#print axioms sample_sum
#print axioms conditional_event
#print axioms conditional_event_le

end Paper7.NormalBarrier.WitnessPoisson
end
