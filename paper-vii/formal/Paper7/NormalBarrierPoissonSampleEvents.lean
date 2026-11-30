import Paper7.NormalBarrierPoissonFixedSample

/-! Identify the count-vector event with a bucket containing exactly
one occurrence among the original ordered draws, with an eligible
suffix. Coincident repeated strings count as separate occurrences. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset
open scoped BigOperators Classical

variable {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

def isolatedSample {n : ℕ} (G : J→Finset S) (x : Fin n→J×S) : Prop :=
  ∃i,(x i).2∈G (x i).1 ∧ ∀k,(x k).1=(x i).1 → k=i

theorem marked_sample (n : ℕ) (positive : 1≤n) (G : J→Finset S)
    (x : Fin n→J×S) (j : J) :
    markedGood n positive (G j) (fun y=>boundedHistogram x (j,y)) ↔
      ∃i,(x i).1=j ∧ (x i).2∈G j ∧ ∀k,(x k).1=j → k=i := by
  constructor
  · rintro ⟨y,hy,hm⟩
    have value (z : S) : (univ.filter (fun k : Fin n=>x k=(j,z))).card=if z=y then 1 else 0 := by
      have e:=congrArg Fin.val (congrFun hm z)
      simpa only [boundedHistogram,singleton_value,histogram_at] using e
    have one : (univ.filter (fun k : Fin n=>x k=(j,y))).card=1 := by simpa using value y
    obtain ⟨i,hi⟩:=Finset.card_eq_one.mp one
    have xi : x i=(j,y) := (mem_filter.mp (show i∈univ.filter (fun k : Fin n=>x k=(j,y)) by rw [hi];simp)).2
    refine ⟨i,by rw [xi],by rw [xi];exact hy,fun k hk=>?_⟩
    by_cases same : (x k).2=y
    · have mem : k∈univ.filter (fun k : Fin n=>x k=(j,y)) :=
        mem_filter.mpr ⟨mem_univ _,Prod.ext hk same⟩
      rw [hi] at mem
      exact mem_singleton.mp mem
    · have zero : (univ.filter (fun i : Fin n=>x i=(j,(x k).2))).card=0 := by simpa only [if_neg same] using value (x k).2
      have empty:=card_eq_zero.mp zero
      have mem : k∈univ.filter (fun i : Fin n=>x i=(j,(x k).2)) :=
        mem_filter.mpr ⟨mem_univ _,Prod.ext hk rfl⟩
      rw [empty] at mem
      exact (notMem_empty k mem).elim
  · rintro ⟨i,hj,hy,unique⟩
    refine ⟨(x i).2,hy,?_⟩
    funext z
    apply Fin.ext
    rw [singleton_value]
    change histogram x (j,z)=if z=(x i).2 then 1 else 0
    rw [histogram_at]
    by_cases same : z=(x i).2
    · have one : univ.filter (fun k : Fin n=>x k=(j,z))={i} := by
        ext k
        simp only [mem_filter,mem_univ,true_and,mem_singleton]
        constructor
        · intro hk;exact unique k (congrArg Prod.fst hk)
        · intro hk;subst k;exact Prod.ext hj same.symm
      rw [one,card_singleton,if_pos same]
    · have empty : univ.filter (fun k : Fin n=>x k=(j,z))=∅ := by
        apply filter_eq_empty_iff.mpr
        intro k _ hk
        have hki:=unique k (congrArg Prod.fst hk)
        subst k
        exact same (congrArg Prod.snd hk).symm
      rw [empty,card_empty,if_neg same]

theorem noGood_sample (n : ℕ) (positive : 1≤n) (G : J→Finset S) (x : Fin n→J×S) :
    noGood n positive G (boundedHistogram x) ↔ ¬isolatedSample G x := by
  constructor
  · intro h ⟨i,hi,unique⟩
    exact h (x i).1 ((marked_sample n positive G x (x i).1).mpr ⟨i,rfl,hi,unique⟩)
  · intro h j hj
    obtain ⟨i,hi,good,unique⟩:=(marked_sample n positive G x j).mp hj
    apply h
    exact ⟨i,by simpa only [hi] using good,fun k hk=>unique k (hk.trans hi)⟩

theorem failure_count [Nonempty J] [Nonempty S] (n : ℕ) (positive : 1≤n)
    (buckets : Fintype.card J=n) (G : J→Finset S) (half : ∀j,Fintype.card S≤2*(G j).card) :
    ((univ.filter (fun x : Fin n→J×S=>¬isolatedSample G x)).card:ℝ)/(Fintype.card (J×S):ℝ)^n≤
      (4*(n:ℝ)+2)*(1-1/(2*Real.exp 1))^n := by
  have h:=fixed_sample_failure n positive buckets G half
  unfold uniformMean at h
  simpa only [noGood_sample,Records.ind,Finset.card_eq_sum_ones,Finset.sum_filter,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using h

#print axioms marked_sample
#print axioms failure_count

end Paper7.NormalBarrier.WitnessPoisson
end
