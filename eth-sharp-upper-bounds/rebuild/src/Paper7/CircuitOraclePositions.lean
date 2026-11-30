import Paper7.CircuitOracleMemo
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The few-positive full log and the first j positive positions are
finite subsets of the real Q probe slots. In the large case the set
is downward closed inside the full positive log. -/

namespace Paper7.CircuitLanguages.Hidden
open scoped BigOperators

def patterns (Q j : ℕ) := (Finset.range j).biUnion (fun k => (Finset.range Q).powersetCard k)

theorem pattern_count (Q j : ℕ) : (patterns Q j).card=∑k∈Finset.range j,Q.choose k := by
  rw [patterns,Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i _ k _ ne
    apply Finset.disjoint_left.mpr
    intro s hi hk
    exact ne ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hk).2)

theorem early_set (V : Finset ℕ) (j : ℕ) (le : j≤V.card) :
    ∃P:Finset ℕ,P⊆V ∧ P.card=j ∧ ∀i∈P,∀t∈V,t<i→t∈P := by
  induction j generalizing V with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
  | succ j ih =>
    have nonempty := Finset.card_pos.mp (by omega : 0<V.card)
    let m := V.min' nonempty
    have hm : m∈V := Finset.min'_mem _ _
    have next : j≤(V.erase m).card := by rw [Finset.card_erase_of_mem hm]; omega
    obtain ⟨T,subset,card,early⟩ := ih (V.erase m) next
    refine ⟨insert m T,Finset.insert_subset hm (subset.trans (Finset.erase_subset ..)),?_,?_⟩
    · have omitM : m∉T := fun h => Finset.notMem_erase m V (subset h)
      rw [Finset.card_insert_of_notMem omitM,card]
    · intro i hi t tv lt
      rcases Finset.mem_insert.mp hi with rfl|hit
      · exact False.elim ((Nat.not_lt_of_ge (Finset.min'_le V t tv)) lt)
      · by_cases same : t=m
        · exact Finset.mem_insert.mpr (Or.inl same)
        · exact Finset.mem_insert_of_mem (early i hit t (Finset.mem_erase.mpr ⟨same,tv⟩) lt)

namespace Routine
variable {A S O : Type} [DecidableEq A] (R : Routine A S O)

def positives (s : S) (table : A→Bool) (Q : ℕ) :=
  (Finset.range Q).filter (fun i => R.positive s (fun _ => table) i=true)

def guess (P : Finset ℕ) (i : ℕ) := decide (i∈P)

def predicted (s : S) (P : Finset ℕ) (Q : ℕ) := R.output (R.replay s (fun i _ => guess P i) Q).state

theorem low_transcript (s : S) (table : A→Bool) (Q j : ℕ) (small : (R.positives s table Q).card<j) :
    ∃P∈patterns Q j,R.output (R.raw s table Q)=R.predicted s P Q := by
  let P := R.positives s table Q
  have sub : P⊆Finset.range Q := Finset.filter_subset _ _
  refine ⟨P,Finset.mem_biUnion.mpr ⟨P.card,Finset.mem_range.mpr small,Finset.mem_powersetCard.mpr ⟨sub,rfl⟩⟩,?_⟩
  have eq := R.replay_positions s (fun _ => table) (guess P) Q (fun i lt => by simp [guess,P,positives,lt])
  rw [←(R.replay_actual s table Q).1,predicted,eq]

theorem high_transcript (s : S) (table : A→Bool) (Q j : ℕ) (many : j≤(R.positives s table Q).card) :
    ∃P∈(Finset.range Q).powersetCard j,∀i∈P,∃a,R.site s (fun t _ => guess P t) i=some a ∧ table a=true := by
  let V := R.positives s table Q
  obtain ⟨P,sub,size,early⟩ := early_set V j many
  have loc : V⊆Finset.range Q := Finset.filter_subset _ _
  refine ⟨P,Finset.mem_powersetCard.mpr ⟨sub.trans loc,size⟩,?_⟩
  intro i hi
  have time := Finset.mem_range.mp (loc (sub hi))
  have answer := (Finset.mem_filter.mp (sub hi)).2
  have prefixEq : ∀t,t<i→guess P t=R.positive s (fun _ => table) t := by
    intro t lt
    have inTime := lt.trans time
    have iff : t∈P ↔ t∈V := ⟨fun h => sub h,fun h => early i hi t h lt⟩
    simp [guess,iff,V,positives,inTime]
  have frame := R.replay_positions s (fun _ => table) (guess P) i prefixEq
  change (R.site s (fun _ => table) i).any table=true at answer
  cases site : R.site s (fun _ => table) i with
  | none => simp [site] at answer
  | some a =>
    refine ⟨a,?_,by simpa [site] using answer⟩
    simpa only [Routine.site,frame] using site

end Routine
end Paper7.CircuitLanguages.Hidden
#print axioms Paper7.CircuitLanguages.Hidden.Routine.high_transcript
