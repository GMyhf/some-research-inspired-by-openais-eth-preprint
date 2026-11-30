import Paper7.NormalBarrierSparse
import Mathlib.Data.Finset.BooleanAlgebra

/-! Literal singleton polynomials realize every required point in the
sparse test ball with exactly 2^|D| different nonzero coefficients.
Coupling the actual adaptive protocols on these input tables proves
the deterministic and the random expected query lower bounds. -/

namespace Paper7.NormalBarrier
open scoped BigOperators
open CapacityPatternsFinite QueryBarrier

variable {V R:Type*} [DecidableEq V] [Fintype V] [CommRing R]

def deltaTerms (D:Finset V) := D.powerset.image (fun T => Dᶜ∪T)

def deltaCoeff (D T:Finset V) : R := (-1)^(T∩D).card

theorem delta_inj (D:Finset V) {s t:Finset V} (hs:s⊆D) (ht:t⊆D) (eq:Dᶜ∪s=Dᶜ∪t) : s=t := by
  ext i
  by_cases h:i∈D
  · have e := Finset.ext_iff.mp eq i
    simpa [h] using e
  · exact ⟨fun z => (h (hs z)).elim,fun z => (h (ht z)).elim⟩

theorem delta_card (D:Finset V) : (deltaTerms D).card=2^D.card := by
  rw [deltaTerms,Finset.card_image_of_injOn,Finset.card_powerset]
  intro a ha b hb e
  exact delta_inj D (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb) e

omit [Fintype V] in
theorem delta_nonzero [Nontrivial R] (D T:Finset V) : deltaCoeff (R := R) D T≠0 :=
  (IsUnit.neg isUnit_one).pow _ |>.ne_zero

omit [Fintype V] in
private theorem alternating (S:Finset V) :
    (∑T∈S.powerset,(-1:R)^T.card)=if S=∅ then 1 else 0 := by
  have h := congrArg (Int.castRingHom R) (Finset.sum_powerset_neg_one_pow_card (x := S))
  by_cases e:S=∅
  · simp [e]
  · simpa [e] using h

theorem delta_eval (D E:Finset V) : moment (deltaTerms D) (deltaCoeff (R := R) D) E=if D=E then 1 else 0 := by
  unfold moment deltaTerms
  rw [Finset.sum_image (fun a ha b hb eq => delta_inj D (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb) eq)]
  have ds (T:Finset V) (sub:T⊆D) : (Dᶜ∪T)∩D=T := by
    ext i
    by_cases h:i∈D
    · simp [h]
    · have nm : i∉T := fun ht => h (sub ht)
      simp [h,nm]
  by_cases h:E⊆D
  · have dis : Disjoint Dᶜ E := by
      apply Finset.disjoint_left.mpr
      intro i hi hE
      exact Finset.mem_compl.mp hi (h hE)
    have terms : ∀T∈D.powerset,(if Disjoint (Dᶜ∪T) E then deltaCoeff (R := R) D (Dᶜ∪T) else 0)=
        if Disjoint T E then (-1:R)^T.card else 0 := by
      intro T ht
      simp only [deltaCoeff,ds T (Finset.mem_powerset.mp ht),Finset.disjoint_union_left,dis,true_and]
    rw [Finset.sum_congr rfl terms,←Finset.sum_filter]
    have parts : D.powerset.filter (fun T => Disjoint T E)=(D\E).powerset := by
      ext T
      simp only [Finset.mem_filter,Finset.mem_powerset,Finset.disjoint_left]
      constructor
      · exact fun T0 i hi => Finset.mem_sdiff.mpr ⟨T0.1 hi,T0.2 hi⟩
      · exact fun T0 => ⟨fun _ hi => (Finset.mem_sdiff.mp (T0 hi)).1,fun _ hi => (Finset.mem_sdiff.mp (T0 hi)).2⟩
    rw [parts,alternating]
    have test : D\E=∅ ↔ D=E := by rw [Finset.sdiff_eq_empty_iff_subset]; exact ⟨fun de => Finset.Subset.antisymm de h,fun eq => eq.le⟩
    simp only [test]
  · have nd : ¬Disjoint Dᶜ E := by
      intro dis
      apply h
      intro i hi
      by_contra! miss
      exact Finset.disjoint_left.mp dis (Finset.mem_compl.mpr miss) hi
    have ne : D≠E := fun eq => h (eq ▸ Finset.Subset.rfl)
    simp [Finset.disjoint_union_left,nd,ne]

def readBool (T:Finset (Finset V)) (c:Finset V→ZMod 2) (D:Finset V) := decide (moment T c D≠0)

theorem read_delta (D:Finset V) : readBool (deltaTerms D) (deltaCoeff D)=singletonTable D := by
  funext E
  by_cases hit:D=E <;> simp [readBool,singletonTable,delta_eval,hit,eq_comm]

def sparseClass (t:ℕ) (f:Finset V→Bool) := ∃T:Finset (Finset V),∃c:Finset V→ZMod 2,
  T.card≤t ∧ (∀A∈T,c A≠0) ∧ f=readBool T c

theorem test_ball_complete (t:ℕ) {f:Finset V→Bool} (hf:sparseClass t f) :
    (∃D,f D=true) ↔ ∃D∈informationSet V (min (Fintype.card V) (Nat.log 2 t)),f D=true := by
  refine ⟨?_,fun ⟨D,_,h⟩ => ⟨D,h⟩⟩
  rintro ⟨D,hit⟩
  obtain ⟨T,c,cap,valid,rfl⟩ := hf
  have ne : T.Nonempty := by
    by_contra! he
    have ze : T=∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [ze,readBool,moment] at hit
  obtain ⟨Q,within,z⟩ := sparse_radius T c t ne valid cap
  exact ⟨Q,within,decide_eq_true z⟩

theorem singleton_in_class (t:ℕ) (tp:0<t) {D:Finset V} (h:D.card≤Nat.log 2 t) : sparseClass t (singletonTable D) := by
  refine ⟨deltaTerms D,deltaCoeff D,?_,fun A _ => delta_nonzero D A,(read_delta D).symm⟩
  rw [delta_card]
  exact (Nat.pow_le_pow_right (by decide : 0<2) h).trans (Nat.pow_log_le_self 2 tp.ne')

theorem compelled_points {β:Type*} (t:ℕ) (tp:0<t) (P:Protocol (Finset V) β) (zero:P.eval zeroTable=false)
    (correct:∀f,sparseClass t f→(∃D,f D=true)→P.eval f=true) :
    informationSet V (min (Fintype.card V) (Nat.log 2 t))⊆P.footprint zeroTable := by
  intro D h
  exact singleton_must_be_queried P D zero (correct _ (singleton_in_class t tp ((mem_informationSet.mp h).trans (min_le_right ..)))
    ⟨D,by simp [singletonTable]⟩)

theorem sparse_random_price {β Ω:Type*} [Fintype Ω] (t:ℕ) (tp:0<t) (μ:Ω→ℝ) (positive:∀ω,0≤μ ω)
    (P:Ω→Protocol (Finset V) β) (ε:ℝ) (price:∀ω,(P ω).Priced 1) (zero:acceptProb μ P zeroTable≤ε)
    (correct:∀f,sparseClass t f→(∃D,f D=true)→1-ε≤acceptProb μ P f) :
    (1-2*ε)*(volume (Fintype.card V) (min (Fintype.card V) (Nat.log 2 t)):ℝ)≤∑ω,μ ω*(P ω).cost zeroTable := by
  classical
  let B := informationSet V (min (Fintype.card V) (Nat.log 2 t))
  have hit (D) (d:D∈B) : 1-2*ε≤hitProb μ P D := correct_singleton_hit_probability μ positive P ε D zero
    (correct _ (singleton_in_class t tp ((mem_informationSet.mp d).trans (min_le_right ..))) ⟨D,by simp [singletonTable]⟩)
  have all := Finset.sum_le_sum (s := B) hit
  have vol : B.card=volume (Fintype.card V) (min (Fintype.card V) (Nat.log 2 t)) := card_informationSet ..
  have within := Finset.sum_le_sum_of_subset_of_nonneg (f := hitProb μ P) (Finset.subset_univ B) (by
    intro D _ _; apply Finset.sum_nonneg; intro ω _; exact mul_nonneg (positive _) (by split <;> norm_num))
  simp only [Finset.sum_const,nsmul_eq_mul,vol] at all
  rw [total_hit_probability] at within
  rw [mul_comm] at all
  apply all.trans (within.trans _)
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (by simpa using (P ω).footprint_price zeroTable 1 zero_le_one (price ω)) (positive ω)

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.delta_eval
#print axioms Paper7.NormalBarrier.test_ball_complete
#print axioms Paper7.NormalBarrier.sparse_random_price
