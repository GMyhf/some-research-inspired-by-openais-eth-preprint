import Paper7.CircuitOracleKeys
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A single fixed routine may use advice selected with full knowledge
of a hidden table. Count all worlds in which some advice answers every
row. The two contributions use full logs below j and prefixes at j. -/

namespace Paper7.CircuitLanguages.Hidden
open scoped BigOperators
variable {S : Type}

structure Experiment (S : Type) (N A B : ℕ) where
  run : Routine (Cell N A) S (Flags N)
  start : Flags B→S

namespace Experiment
variable (E : Experiment S N A B)

def Successful (u : World N A) (Q : ℕ) := ∃b:Flags B,
  E.run.output (E.run.raw (E.start b) (mark u) Q)=u.1

noncomputable def good (Q : ℕ) : Finset (World N A) := by
  classical exact Finset.univ.filter (fun u => E.Successful u Q)

def lowOut (Q j : ℕ) : Finset (Flags N) :=
  Finset.univ.biUnion (fun b:Flags B => (patterns Q j).image (fun p => E.run.predicted (E.start b) p Q))

noncomputable def highKey (Q j : ℕ) : Finset (Keys N A) :=
  Finset.univ.biUnion (fun b:Flags B => ((Finset.range Q).powersetCard j).biUnion (E.run.keyPool (E.start b)))

theorem lowOut_size (Q j : ℕ) :
    (E.lowOut Q j).card≤2^B*(∑k∈Finset.range j,Q.choose k) := by
  calc
    _ ≤ ∑b:Flags B,((patterns Q j).image (fun p => E.run.predicted (E.start b) p Q)).card := Finset.card_biUnion_le
    _ ≤ ∑_b:Flags B,(patterns Q j).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = _ := by simp [Flags,pattern_count]

theorem highKey_size (Q j : ℕ) :
    (E.highKey Q j).card≤2^B*(Q.choose j*A^(N-j)) := by
  classical
  have each (b : Flags B) :
      (((Finset.range Q).powersetCard j).biUnion (E.run.keyPool (E.start b))).card≤Q.choose j*A^(N-j) := by
    calc
      _ ≤ ∑P∈(Finset.range Q).powersetCard j,(E.run.keyPool (E.start b) P).card := Finset.card_biUnion_le
      _ ≤ ∑_P∈(Finset.range Q).powersetCard j,A^(N-j) := Finset.sum_le_sum (fun p hp => by
        simpa only [(Finset.mem_powersetCard.mp hp).2] using E.run.key_bound (E.start b) p)
      _ = _ := by simp [Finset.card_powersetCard]
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun b _ => each b)).trans_eq (by simp [Flags]))

theorem worlds (Q j : ℕ) :
    (E.good Q).card≤2^B*(∑i∈Finset.range j,Q.choose i)*A^N+
      2^N*(2^B*(Q.choose j*A^(N-j))) := by
  classical
  let lo := E.lowOut Q j ×ˢ (Finset.univ : Finset (Keys N A))
  let hi := (Finset.univ : Finset (Flags N)) ×ˢ E.highKey Q j
  have sub : E.good Q⊆lo∪hi := by
    intro u ok
    obtain ⟨b,correct⟩ := (Finset.mem_filter.mp ok).2
    by_cases little : (E.run.positives (E.start b) (mark u) Q).card<j
    · obtain ⟨P,pm,value⟩ := E.run.low_transcript (E.start b) (mark u) Q j little
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨b,Finset.mem_univ _,Finset.mem_image.mpr ⟨P,pm,value.symm.trans correct⟩⟩,Finset.mem_univ _⟩)
    · obtain ⟨P,pm,keys⟩ := E.run.high_keys (E.start b) u Q j (Nat.le_of_not_gt little)
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨b,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨P,pm,keys⟩⟩⟩)
  have x : lo.card≤2^B*(∑i∈Finset.range j,Q.choose i)*A^N := by
    simpa [lo,Keys] using Nat.mul_le_mul_right (A^N) (E.lowOut_size Q j)
  have y : hi.card≤2^N*(2^B*(Q.choose j*A^(N-j))) := by
    simpa [hi,Flags] using Nat.mul_le_mul_left (2^N) (E.highKey_size Q j)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add x y))

theorem bad_world (Q j : ℕ) (strict : 2^B*(∑i∈Finset.range j,Q.choose i)*A^N+
    2^N*(2^B*(Q.choose j*A^(N-j)))<2^N*A^N) :
    ∃u:World N A,∀b:Flags B,E.run.output (E.run.raw (E.start b) (mark u) Q)≠u.1 := by
  classical
  by_contra! all
  have full : E.good Q=Finset.univ := by
    ext u
    simp only [good,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact all u
  have small := (E.worlds Q j).trans_lt strict
  rw [full,Finset.card_univ] at small
  simp [World,Flags,Keys] at small

end Experiment
end Paper7.CircuitLanguages.Hidden
#print axioms Paper7.CircuitLanguages.Hidden.Experiment.worlds
#print axioms Paper7.CircuitLanguages.Hidden.Experiment.bad_world
