import BinaryTrialSemantics

namespace ETHSharpOuter.BinaryLocal
open ETHSharpOuter.Greedy
open scoped BigOperators

abbrev Word (d : ℕ) := Fin d → Bool
abbrev Matrix (c d : ℕ) := Fin c → Word d

def passes {d : ℕ} (w row : Word d) : Prop :=
  rowPass w (coefficientTrial (fun i : Fin d => i) row)
instance {d : ℕ} (w row : Word d) : Decidable (passes w row) := by
  unfold passes
  infer_instance

def good {c d : ℕ} (forbidden : Finset (Word d)) (Q : Matrix c d) : Prop :=
  ∀ w ∈ forbidden, ∃ r : Fin c, ¬ passes w (Q r)
instance {c d : ℕ} (forbidden : Finset (Word d)) (Q : Matrix c d) :
    Decidable (good forbidden Q) := by
  unfold good
  infer_instance

private def rowFamilyEquiv {c d : ℕ} (w : Word d) :
    {Q : Matrix c d // ∀ r, passes w (Q r)} ≃
      (Fin c → {row : Word d // passes w row}) where
  toFun Q r := ⟨Q.val r, Q.property r⟩
  invFun Q := ⟨fun r => (Q r).val, fun r => (Q r).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem bad_matrix_count {c d : ℕ} (w : Word d) (hit : ∃ i, w i = true) :
    Fintype.card {Q : Matrix c d // ∀ r, passes w (Q r)} = (2^(d-1))^c := by
  obtain ⟨i,hi⟩ := hit
  have hp := exact_half_coefficients w (fun j : Fin d => j) i hi
  have pos : 0 < d := Nat.zero_le i.val |>.trans_lt i.isLt
  have hh : 2^d = 2 * 2^(d-1) := by
    rw [←pow_succ', show d-1+1=d by omega]
  rw [hh] at hp
  have count : Fintype.card {row : Word d // passes w row} = 2^(d-1) := by
    change 2 * Fintype.card {row : Word d // passes w row} = _ at hp
    omega
  rw [Fintype.card_congr (rowFamilyEquiv w)]
  simp [count]

/-- Exact finite union bound for binary parity-check rows. It eliminates
nonzero forbidden words as soon as there are fewer than 2^c of them. -/
theorem local_exists {c d : ℕ} (forbidden : Finset (Word d)) (dp : 0<d)
    (nonzero : ∀ w ∈ forbidden, ∃ i, w i = true)
    (few : forbidden.card < 2^c) :
    ∃ Q : Matrix c d, good forbidden Q := by
  classical
  by_contra! no
  have hbad (Q : Matrix c d) : ∃ w : forbidden, ∀ r, passes w.val (Q r) := by
    have h := no Q
    unfold good at h
    push_neg at h
    obtain ⟨w,hw,h⟩ := h
    exact ⟨⟨w,hw⟩,h⟩
  let f (Q : Matrix c d) : Σ w : forbidden, {R : Matrix c d // ∀ r, passes w.val (R r)} :=
    ⟨(hbad Q).choose, ⟨Q, (hbad Q).choose_spec⟩⟩
  have inj : Function.Injective f := by
    intro Q R eq_
    exact congrArg (fun z => z.2.val) eq_
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_sigma] at bound
  have h (w : forbidden) :
      Fintype.card {R : Matrix c d // ∀ r, passes w.val (R r)} = (2^(d-1))^c :=
    bad_matrix_count w.val (nonzero _ w.property)
  simp_rw [h] at bound
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id] at bound
  have hh : (2^d)^c = 2^c * (2^(d-1))^c := by
    rw [← mul_pow, ←pow_succ', show d-1+1=d by omega]
  rw [hh] at bound
  exact (Nat.not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right few (by positivity))

/-- Ordered search using the supplied ordered matrix sequence. Validity of
the checked result does not assume a successful search. -/
def scan {c d : ℕ} (forbidden : Finset (Word d)) (ordered : List (Matrix c d)) :
    Option (Matrix c d) :=
  ordered.find? (fun Q => decide (good forbidden Q))

theorem scan_sound {c d : ℕ} (forbidden : Finset (Word d)) (ordered : List (Matrix c d))
    {Q : Matrix c d} (hit : scan forbidden ordered = some Q) : good forbidden Q := by
  have h := List.find?_some hit
  exact of_decide_eq_true h

theorem scan_complete {c d : ℕ} (forbidden : Finset (Word d)) (ordered : List (Matrix c d))
    (contains : ∀ Q : Matrix c d, Q ∈ ordered)
    (dp : 0<d) (nonzero : ∀ w ∈ forbidden, ∃ i, w i = true) (few : forbidden.card <2^c) :
    ∃ Q : Matrix c d, scan forbidden ordered = some Q := by
  obtain ⟨Q,hQ⟩ := local_exists forbidden dp nonzero few
  cases he : scan forbidden ordered with
  | none =>
    have h := List.find?_eq_none.mp he Q (contains _)
    have g : decide (good forbidden Q) = true := decide_eq_true hQ
    simp [g] at h
  | some R => exact ⟨R,rfl⟩

#print axioms bad_matrix_count
#print axioms local_exists
#print axioms scan_sound
#print axioms scan_complete
end ETHSharpOuter.BinaryLocal

