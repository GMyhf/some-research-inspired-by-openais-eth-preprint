import Paper7.CapacityPatterns
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite signed-capacity obstruction and binary information sets

The original bits are represented by their set of one positions. An explicit
binary AND/XOR formula interpolates every prescribed labeling on the Hamming
ball. The counting theorem applies to actual contraction patterns and exact
binomial Hamming-ball volumes.
-/

namespace Paper7.CapacityPatternsFinite

open scoped BigOperators symmDiff
open Paper7.CapacityPatterns

variable {ι : Type*}

/-- A concrete binary gate syntax. Constants are elements of the two-element field. -/
inductive Circuit (ι : Type*) where
  | const (b : ZMod 2)
  | input (i : ι)
  | xorGate (left right : Circuit ι)
  | andGate (left right : Circuit ι)

namespace Circuit

def eval [DecidableEq ι] (x : Finset ι) : Circuit ι → ZMod 2
  | .const b => b
  | .input i => if i ∈ x then 1 else 0
  | .xorGate l r => eval x l + eval x r
  | .andGate l r => eval x l * eval x r

/-- Count binary gates; inputs and constant leaves have cost zero. -/
def gates : Circuit ι → ℕ
  | .const _ => 0
  | .input _ => 0
  | .xorGate l r => 1 + gates l + gates r
  | .andGate l r => 1 + gates l + gates r

def monomial (c : ZMod 2) : List ι → Circuit ι
  | [] => .const c
  | i :: is => .andGate (.input i) (monomial c is)

theorem eval_monomial [DecidableEq ι] (x : Finset ι) (c : ZMod 2) (is : List ι) :
    eval x (monomial c is) = if ∀ i ∈ is, i ∈ x then c else 0 := by
  induction is with
  | nil => simp [monomial, eval]
  | cons i is ih =>
    by_cases h : i ∈ x
    · simp [monomial, eval, ih, h]
    · simp [monomial, eval, h]

theorem gates_monomial (c : ZMod 2) (is : List ι) : gates (monomial c is) = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [monomial, gates, ih, Nat.add_comm]

noncomputable def sumMonomials (c : Finset ι → ZMod 2) : List (Finset ι) → Circuit ι
  | [] => .const 0
  | s :: ss => .xorGate (monomial (c s) s.toList) (sumMonomials c ss)

theorem eval_sumMonomials [DecidableEq ι] (x : Finset ι) (c : Finset ι → ZMod 2)
    (ss : List (Finset ι)) :
    eval x (sumMonomials c ss) = (ss.map fun s => if s ⊆ x then c s else 0).sum := by
  induction ss with
  | nil => simp [sumMonomials, eval]
  | cons s ss ih =>
    simp [sumMonomials, eval, eval_monomial, ih, Finset.subset_iff]

theorem gates_sumMonomials (c : Finset ι → ZMod 2) (ss : List (Finset ι)) :
    gates (sumMonomials c ss) = (ss.map fun s => 1 + s.card).sum := by
  induction ss with
  | nil => simp [sumMonomials, gates]
  | cons s ss ih => simp [sumMonomials, gates, gates_monomial, ih]

/-- The formal polynomial of the circuit before Boolean multilinear reduction. -/
noncomputable def polynomial : Circuit ι → MvPolynomial ι (ZMod 2)
  | .const b => MvPolynomial.C b
  | .input i => MvPolynomial.X i
  | .xorGate l r => polynomial l + polynomial r
  | .andGate l r => polynomial l * polynomial r

theorem eval_polynomial [DecidableEq ι] (x : Finset ι) (C : Circuit ι) :
    MvPolynomial.eval (fun i => if i ∈ x then 1 else 0) C.polynomial = C.eval x := by
  induction C <;> simp [polynomial, eval, *]

theorem degree_monomial_le (c : ZMod 2) (is : List ι) :
    (monomial c is).polynomial.totalDegree ≤ is.length := by
  induction is with
  | nil => simp [monomial, polynomial]
  | cons i is ih =>
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa [polynomial, MvPolynomial.totalDegree_X, Nat.add_comm] using Nat.add_le_add_left ih 1

theorem degree_sumMonomials_le (c : Finset ι → ZMod 2) (ss : List (Finset ι)) (d : ℕ)
    (h : ∀ s ∈ ss, s.card ≤ d) : (sumMonomials c ss).polynomial.totalDegree ≤ d := by
  induction ss with
  | nil => simp [sumMonomials, polynomial]
  | cons s ss ih =>
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (degree_monomial_le _ _).trans (by simpa using h s (by simp))
    · exact ih fun t ht => h t (by simp [ht])

end Circuit

/-- All support sets of Hamming weight at most d. -/
noncomputable def informationSet (ι : Type*) [Fintype ι] (d : ℕ) : Finset (Finset ι) :=
  Finset.univ.filter fun s => s.card ≤ d

@[simp] theorem mem_informationSet [Fintype ι] {d : ℕ} {s : Finset ι} :
    s ∈ informationSet ι d ↔ s.card ≤ d := by simp [informationSet]

/-- The exact binary Hamming-ball volume. -/
def volume (w d : ℕ) : ℕ := ∑ j ∈ Finset.range (d + 1), w.choose j

theorem card_informationSet (ι : Type*) [Fintype ι] (d : ℕ) :
    (informationSet ι d).card = volume (Fintype.card ι) d := by
  classical
  let layer := fun j => (Finset.univ : Finset ι).powersetCard j
  have hset : informationSet ι d = (Finset.range (d + 1)).biUnion layer := by
    ext s
    simp only [mem_informationSet, Finset.mem_biUnion, Finset.mem_range,
      layer, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hs
      exact ⟨s.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hset, Finset.card_biUnion ((Finset.univ : Finset ι).pairwise_disjoint_powersetCard.set_pairwise _)]
  simp [volume, Finset.card_powersetCard]

/-- Invert the subset evaluation matrix by strong induction on the proper subsets. -/
def coefficient [DecidableEq ι] (label : Finset ι → ZMod 2) : Finset ι → ZMod 2 :=
  Finset.strongInduction fun s prev =>
    label s - ∑ t : s.ssubsets, prev t.1 (Finset.mem_ssubsets.mp t.2)

theorem coefficient_step [DecidableEq ι] (label : Finset ι → ZMod 2) (s : Finset ι) :
    coefficient label s = label s - ∑ t ∈ s.ssubsets, coefficient label t := by
  unfold coefficient
  rw [Finset.strongInduction_eq]
  rw [Finset.sum_coe_sort]

theorem subset_sum_coefficient [DecidableEq ι] (label : Finset ι → ZMod 2) (s : Finset ι) :
    (∑ t ∈ s.powerset, coefficient label t) = label s := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self s)]
  change (∑ t ∈ s.ssubsets, coefficient label t) + coefficient label s = _
  rw [coefficient_step label s]
  simp

/-- The explicit degree-at-most-d formula, with one square-free monomial per information row. -/
noncomputable def interpolant [Fintype ι] [DecidableEq ι]
    (d : ℕ) (label : Finset ι → ZMod 2) : Circuit ι :=
  Circuit.sumMonomials (coefficient label) (informationSet ι d).toList

theorem interpolant_gates_le [Fintype ι] [DecidableEq ι] (d : ℕ) (label : Finset ι → ZMod 2) :
    (interpolant d label).gates ≤ (informationSet ι d).card * (1 + d) := by
  rw [interpolant, Circuit.gates_sumMonomials, Finset.sum_map_toList]
  calc
    _ ≤ ∑ _s ∈ informationSet ι d, (1 + d) := Finset.sum_le_sum fun _ hs =>
      Nat.add_le_add_left (mem_informationSet.mp hs) 1
    _ = _ := by simp

theorem interpolant_eval [Fintype ι] [DecidableEq ι] {d : ℕ} (label : Finset ι → ZMod 2)
    (x : Finset ι) (hx : x.card ≤ d) : Circuit.eval x (interpolant d label) = label x := by
  rw [interpolant, Circuit.eval_sumMonomials, Finset.sum_map_toList, ← Finset.sum_filter]
  have hset : (informationSet ι d).filter (· ⊆ x) = x.powerset := by
    ext s
    simp only [Finset.mem_filter, mem_informationSet, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨(Finset.card_le_card h).trans hx, h⟩⟩
  rw [hset, subset_sum_coefficient]

theorem interpolant_totalDegree_le [Fintype ι] [DecidableEq ι] (d : ℕ)
    (label : Finset ι → ZMod 2) : (interpolant d label).polynomial.totalDegree ≤ d := by
  apply Circuit.degree_sumMonomials_le
  intro s hs
  exact mem_informationSet.mp (Finset.mem_toList.mp hs)

/-- A labeling of the information set is the finite set of its positive rows. -/
abbrev Row (ι : Type*) [Fintype ι] (d : ℕ) := ↥(informationSet ι d)

noncomputable def acceptedRows [Fintype ι] [DecidableEq ι] (d : ℕ) (C : Circuit ι) : Finset (Row ι d) :=
  Finset.univ.filter fun s => Circuit.eval s.1 C ≠ 0

/-- Every labeling has an explicitly bounded binary formula. -/
theorem realizes_every_label [Fintype ι] [DecidableEq ι] (d : ℕ) (T : Finset (Row ι d)) :
    ∃ C : Circuit ι, C.gates ≤ (informationSet ι d).card * (1 + d) ∧
      C.polynomial.totalDegree ≤ d ∧ acceptedRows d C = T := by
  classical
  let label (s : Finset ι) : ZMod 2 :=
    if hs : s ∈ informationSet ι d then (if (⟨s, hs⟩ : Row ι d) ∈ T then 1 else 0) else 0
  refine ⟨interpolant d label, interpolant_gates_le d label, interpolant_totalDegree_le d label, ?_⟩
  ext x
  simp only [acceptedRows, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [interpolant_eval label x.1 (mem_informationSet.mp x.2)]
  simp only [label, dif_pos x.2]
  by_cases h : x ∈ T <;> simp [h]

/-- Hamming ball obtained by flipping up to r coordinates of a Boolean labeling. -/
noncomputable def hammingBall {I : Type*} [Fintype I] [DecidableEq I]
    (c : Finset I) (r : ℕ) : Finset (Finset I) :=
  (informationSet I r).image (c ∆ ·)

theorem card_hammingBall {I : Type*} [Fintype I] [DecidableEq I] (c : Finset I) (r : ℕ) :
    (hammingBall c r).card = volume (Fintype.card I) r := by
  rw [hammingBall, Finset.card_image_of_injective _ (symmDiff_right_injective c), card_informationSet]

theorem mem_hammingBall {I : Type*} [Fintype I] [DecidableEq I] (c T : Finset I) (r : ℕ) :
    T ∈ hammingBall c r ↔ (c ∆ T).card ≤ r := by
  constructor
  · rintro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    simpa using (mem_informationSet.mp he)
  · intro h
    exact Finset.mem_image.mpr ⟨c ∆ T, mem_informationSet.mpr h, symmDiff_symmDiff_cancel_left c T⟩

/-- If the exact union bound is smaller than the Boolean cube there is a labeling
whose distance from every allowed prediction exceeds r. -/
theorem uncovered_label {I : Type*} [Fintype I] [DecidableEq I]
    (centres : Finset (Finset I)) (r : ℕ)
    (h : centres.card * volume (Fintype.card I) r < 2 ^ Fintype.card I) :
    ∃ T : Finset I, ∀ c ∈ centres, r < (c ∆ T).card := by
  classical
  let cover := centres.biUnion fun c => hammingBall c r
  have hcover : cover.card < Fintype.card (Finset I) := by
    calc
      _ ≤ ∑ c ∈ centres, (hammingBall c r).card := Finset.card_biUnion_le
      _ = centres.card * volume (Fintype.card I) r := by simp [card_hammingBall]
      _ < Fintype.card (Finset I) := by simpa using h
  have hmiss : ∃ T, T ∉ cover := by
    by_contra! hall
    rw [Finset.eq_univ_of_forall hall, Finset.card_univ] at hcover
    exact (Nat.lt_irrefl _) hcover
  obtain ⟨T, hT⟩ := hmiss
  refine ⟨T, fun c hc => ?_⟩
  by_contra! hnear
  exact hT (Finset.mem_biUnion.mpr ⟨c, hc, (mem_hammingBall _ _ _).mpr hnear⟩)

section Family

variable {K I H V P : Type*} [Field K] [Fintype I] [Fintype V] [Fintype P]

/-- The actual range of the predicate map as all scalar table values vary. -/
noncomputable def familyPatterns (compatible : I → Finset H) (slot : I → H → V → P) :
    Finset (Finset I) := by
  classical
  exact (Set.range (contractionPattern (K := K) compatible slot)).toFinite.toFinset

omit [Fintype P] in
theorem mem_familyPatterns (compatible : I → Finset H) (slot : I → H → V → P) (a : P → K) :
    contractionPattern compatible slot a ∈ familyPatterns (K := K) compatible slot := by
  classical
  simpa only [familyPatterns, Set.Finite.mem_toFinset] using
    (Set.mem_range_self a : contractionPattern compatible slot a ∈
      Set.range (contractionPattern (K := K) compatible slot))

theorem card_familyPatterns_le (compatible : I → Finset H) (slot : I → H → V → P) :
    (familyPatterns (K := K) compatible slot).card ≤
      (Fintype.card I * Fintype.card V + Fintype.card P).choose (Fintype.card P) := by
  classical
  let A := Set.range (contractionPattern (K := K) compatible slot)
  letI := A.toFinite.fintype
  have he : (familyPatterns (K := K) compatible slot).card = Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact Set.Finite.card_toFinset A.toFinite
  exact he.trans_le (contractionPattern_card_le compatible slot)

end Family

/-- Finite A3/A3b for genuine tensor contractions over any field. Different
topologies may have different parameter, internal-assignment and vertex types.
The distance counts disagreements on the same uniform information set. -/
theorem finite_signed_obstruction
    {K T : Type*} [Field K] [Fintype T] [Fintype ι] [DecidableEq ι]
    (d r : ℕ) {H V P : T → Type*} [∀ t, Fintype (V t)] [∀ t, Fintype (P t)]
    (compatible : ∀ t, Row ι d → Finset (H t))
    (slot : ∀ t, Row ι d → H t → V t → P t)
    (h : (∑ t, (Fintype.card (Row ι d) * Fintype.card (V t) +
            Fintype.card (P t)).choose (Fintype.card (P t))) *
          volume (Fintype.card (Row ι d)) r < 2 ^ Fintype.card (Row ι d)) :
    ∃ C : Circuit ι, C.gates ≤ volume (Fintype.card ι) d * (1 + d) ∧
      C.polynomial.totalDegree ≤ d ∧ ∀ t (a : P t → K), r < (contractionPattern (compatible t) (slot t) a ∆
        acceptedRows d C).card := by
  classical
  let centres := Finset.univ.biUnion fun t => familyPatterns (K := K) (compatible t) (slot t)
  have hc : centres.card ≤ ∑ t, (Fintype.card (Row ι d) * Fintype.card (V t) +
      Fintype.card (P t)).choose (Fintype.card (P t)) := by
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
      card_familyPatterns_le (K := K) (compatible t) (slot t))
  obtain ⟨target, hfar⟩ := uncovered_label centres r ((Nat.mul_le_mul_right _ hc).trans_lt h)
  obtain ⟨C, hg, hdeg, hC⟩ := realizes_every_label d target
  refine ⟨C, by simpa [card_informationSet] using hg, hdeg, ?_⟩
  intro t a
  rw [hC]
  exact hfar _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
    mem_familyPatterns (compatible t) (slot t) a⟩)

/-- Double counting for arbitrary real probability masses on the finite set of
prediction patterns (or on any finite collection of seeds). -/
theorem randomized_bad_row {I S : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype S]
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hnorm : ∑ s, p s = 1)
    (errors : S → Finset I) (m : ℕ) (hm : ∀ s, m ≤ (errors s).card) :
    ∃ i : I, (m : ℝ) ≤ Fintype.card I * (∑ s, if i ∈ errors s then p s else 0) := by
  classical
  let mass (i : I) := ∑ s, if i ∈ errors s then p s else 0
  have htotal : (∑ i, mass i) = ∑ s, p s * ((errors s).card : ℝ) := by
    unfold mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have hmin : (m : ℝ) ≤ ∑ i, mass i := by
    rw [htotal]
    calc
      _ = ∑ s, p s * (m : ℝ) := by rw [← Finset.sum_mul, hnorm, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast hm s) (hp s)
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image mass Finset.univ_nonempty
  refine ⟨i, hmin.trans ?_⟩
  calc
    (∑ j, mass j) ≤ ∑ _j : I, mass i := Finset.sum_le_sum hi
    _ = _ := by simp [mass]

end Paper7.CapacityPatternsFinite

#print axioms Paper7.CapacityPatternsFinite.Circuit.eval_monomial
#print axioms Paper7.CapacityPatternsFinite.Circuit.gates_monomial
#print axioms Paper7.CapacityPatternsFinite.Circuit.eval_sumMonomials
#print axioms Paper7.CapacityPatternsFinite.Circuit.gates_sumMonomials
#print axioms Paper7.CapacityPatternsFinite.mem_informationSet
#print axioms Paper7.CapacityPatternsFinite.card_informationSet
#print axioms Paper7.CapacityPatternsFinite.coefficient_step
#print axioms Paper7.CapacityPatternsFinite.subset_sum_coefficient
#print axioms Paper7.CapacityPatternsFinite.interpolant_gates_le
#print axioms Paper7.CapacityPatternsFinite.interpolant_eval
#print axioms Paper7.CapacityPatternsFinite.realizes_every_label
#print axioms Paper7.CapacityPatternsFinite.card_hammingBall
#print axioms Paper7.CapacityPatternsFinite.mem_hammingBall
#print axioms Paper7.CapacityPatternsFinite.uncovered_label
#print axioms Paper7.CapacityPatternsFinite.mem_familyPatterns
#print axioms Paper7.CapacityPatternsFinite.card_familyPatterns_le
#print axioms Paper7.CapacityPatternsFinite.finite_signed_obstruction
#print axioms Paper7.CapacityPatternsFinite.Circuit.eval_polynomial
#print axioms Paper7.CapacityPatternsFinite.Circuit.degree_monomial_le
#print axioms Paper7.CapacityPatternsFinite.Circuit.degree_sumMonomials_le
#print axioms Paper7.CapacityPatternsFinite.interpolant_totalDegree_le
#print axioms Paper7.CapacityPatternsFinite.randomized_bad_row
