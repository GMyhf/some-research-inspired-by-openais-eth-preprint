import Paper7.GlobalWeightedRoundBounds

/-! Literal nonadaptive algorithms attain the two exact GB5 bounds.
All local OR trees, signed offsets, weights, bit positions and calls are
specified. The lower bound also applies to arbitrary adaptive algorithms.
-/
namespace Paper7.GlobalWeighted
open scoped Classical
open NormalBarrier.Adaptive

variable {I : Type*}

def scan (decode : (ℕ → Bool) → Bool) : List (Query I) → Bool → Algorithm (Query I) (ℕ → Bool)
  | [], b => .halt b
  | q::qs, b => .ask q (fun r => scan decode qs (b || decode r))

theorem scan_value (decode : (ℕ → Bool) → Bool) (qs : List (Query I)) (b : Bool) (x : I → Bool) :
    evaluate Query.read x (scan decode qs b) = true ↔
      b = true ∨ ∃ q ∈ qs, decode (q.read x) = true := by
  induction qs generalizing b with
  | nil => simp [scan, evaluate]
  | cons q qs ih =>
    simp only [scan, evaluate, ih, Bool.or_eq_true, List.mem_cons]
    aesop

theorem scan_path_length (decode : (ℕ → Bool) → Bool) (qs : List (Query I)) (b : Bool) (x : I → Bool) :
    (path Query.read x (scan decode qs b)).length = qs.length := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih => simp only [scan, path, List.length_cons, ih]

theorem scan_path_mem (decode : (ℕ → Bool) → Bool) (qs : List (Query I)) (b : Bool) (x : I → Bool) :
    ∀ q ∈ path Query.read x (scan decode qs b), q ∈ qs := by
  induction qs generalizing b with
  | nil => simp [scan, path]
  | cons q qs ih =>
    intro r hr
    simp only [scan, path, List.mem_cons] at hr ⊢
    exact hr.elim Or.inl (fun h => Or.inr (ih _ r h))

theorem false_iff_zero (P : Algorithm (Query I) (ℕ → Bool))
    (h : ∀ x, evaluate Query.read x P = true ↔ ∃ i, x i = true) :
    ∀ x, evaluate Query.read x P = false ↔ x = zeroTable := by
  intro x
  rw [Bool.eq_false_iff, ne_eq, h x]
  simp [funext_iff, zeroTable]

def singleQueries (M j t : ℕ) : List (Query (Fin M)) :=
  List.ofFn (fun b : Fin (ceiling M (2^j*t)) =>
    singleQuery j t (group M (2^j) t b.val) (group_depth M (2^j) t b.val))

def singleAlgorithm (M j t : ℕ) : Algorithm (Query (Fin M)) (ℕ → Bool) :=
  scan (fun r => r j) (singleQueries M j t) false

theorem singleAlgorithm_correct (M j t : ℕ) (ht : 0 < t) :
    ∀ x, evaluate Query.read x (singleAlgorithm M j t) = false ↔ x = zeroTable := by
  apply false_iff_zero
  intro x
  rw [singleAlgorithm, scan_value]
  simp only [Bool.false_eq_true, false_or]
  have eq : (∃ q ∈ singleQueries M j t, q.read x j = true) ↔
      ∃ b : Fin (ceiling M (2^j*t)), ∃ a : Fin (2^j), (group M (2^j) t b.val a).run x = true := by
    constructor
    · rintro ⟨q,hq,hx⟩
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨b,(single_answer ..).mp hx⟩
    · rintro ⟨b,hb⟩
      exact ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,(single_answer ..).mpr hb⟩
  exact eq.trans (groups_cover M (2^j) t (pow_pos (by decide) _) ht x)

theorem singleAlgorithm_length (M j t : ℕ) (x : Fin M → Bool) :
    (path Query.read x (singleAlgorithm M j t)).length = ceiling M (t*2^j) := by
  rw [singleAlgorithm, scan_path_length]
  simp [singleQueries, Nat.mul_comm]

theorem singleAlgorithm_legal (M j t : ℕ) (x : Fin M → Bool) :
    ∀ q ∈ path Query.read x (singleAlgorithm M j t), SingleLegal j t q := by
  intro q hq
  have mem := scan_path_mem (fun r => r j) (singleQueries M j t) false x q hq
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp mem
  exact ⟨rfl,fun _ => le_rfl⟩

def wordDecode (w : ℕ) (r : ℕ → Bool) : Bool := decide (∃ j ∈ Finset.range w, r j = true)

def wordQueries (M w t : ℕ) : List (Query (Fin M)) :=
  List.ofFn (fun b : Fin (ceiling M ((2^w-1)*t)) =>
    wordQuery w t (group M (2^w-1) t b.val) (group_depth M (2^w-1) t b.val))

def wordAlgorithm (M w t : ℕ) : Algorithm (Query (Fin M)) (ℕ → Bool) :=
  scan (wordDecode w) (wordQueries M w t) false

theorem wordAlgorithm_correct (M w t : ℕ) (hw : 0 < w) (ht : 0 < t) :
    ∀ x, evaluate Query.read x (wordAlgorithm M w t) = false ↔ x = zeroTable := by
  apply false_iff_zero
  intro x
  rw [wordAlgorithm, scan_value]
  simp only [Bool.false_eq_true, false_or]
  have positive : 0 < 2^w-1 := by have := Nat.one_lt_two_pow (by omega : w ≠ 0); omega
  have eq : (∃ q ∈ wordQueries M w t, wordDecode w (q.read x) = true) ↔
      ∃ b : Fin (ceiling M ((2^w-1)*t)), ∃ a : Fin (2^w-1), (group M (2^w-1) t b.val a).run x = true := by
    constructor
    · rintro ⟨q,hq,hx⟩
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨b,(word_answer ..).mp (of_decide_eq_true hx)⟩
    · rintro ⟨b,hb⟩
      exact ⟨_,List.mem_ofFn.mpr ⟨b,rfl⟩,decide_eq_true ((word_answer ..).mpr hb)⟩
  exact eq.trans (groups_cover M (2^w-1) t positive ht x)

theorem wordAlgorithm_length (M w t : ℕ) (x : Fin M → Bool) :
    (path Query.read x (wordAlgorithm M w t)).length = ceiling M (t*(2^w-1)) := by
  rw [wordAlgorithm, scan_path_length]
  simp [wordQueries, Nat.mul_comm]

theorem wordAlgorithm_legal (M w t : ℕ) (x : Fin M → Bool) :
    ∀ q ∈ path Query.read x (wordAlgorithm M w t), WordLegal w t q := by
  intro q hq
  have mem := scan_path_mem (wordDecode w) (wordQueries M w t) false x q hq
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp mem
  exact ⟨rfl,fun _ => le_rfl⟩

theorem single_optimum (M j t : ℕ) (ht : 0 < t) :
    (∃ P : Algorithm (Query (Fin M)) (ℕ → Bool),
      (∀ x, evaluate Query.read x P = false ↔ x = zeroTable) ∧
      (∀ x q, q ∈ path Query.read x P → SingleLegal j t q) ∧
      ∀ x, (path Query.read x P).length = ceiling M (t*2^j)) ∧
    (∀ P : Algorithm (Query (Fin M)) (ℕ → Bool),
      (∀ x, evaluate Query.read x P = false ↔ x = zeroTable) →
      (∀ q ∈ path Query.read zeroTable P, SingleLegal j t q) →
      ceiling M (t*2^j) ≤ (path Query.read zeroTable P).length) := by
  refine ⟨⟨singleAlgorithm M j t, singleAlgorithm_correct M j t ht,
    singleAlgorithm_legal M j t, singleAlgorithm_length M j t⟩, ?_⟩
  intro P hc hl
  simpa using single_lower P j t ht hc hl

theorem word_optimum (M w t : ℕ) (hw : 0 < w) (ht : 0 < t) :
    (∃ P : Algorithm (Query (Fin M)) (ℕ → Bool),
      (∀ x, evaluate Query.read x P = false ↔ x = zeroTable) ∧
      (∀ x q, q ∈ path Query.read x P → WordLegal w t q) ∧
      ∀ x, (path Query.read x P).length = ceiling M (t*(2^w-1))) ∧
    (∀ P : Algorithm (Query (Fin M)) (ℕ → Bool),
      (∀ x, evaluate Query.read x P = false ↔ x = zeroTable) →
      (∀ q ∈ path Query.read zeroTable P, WordLegal w t q) →
      ceiling M (t*(2^w-1)) ≤ (path Query.read zeroTable P).length) := by
  refine ⟨⟨wordAlgorithm M w t, wordAlgorithm_correct M w t hw ht,
    wordAlgorithm_legal M w t, wordAlgorithm_length M w t⟩, ?_⟩
  intro P hc hl
  simpa using word_lower P w t hw ht hc hl

#print axioms single_optimum
#print axioms word_optimum
end Paper7.GlobalWeighted
