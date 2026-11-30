import CP131.ActualDivisionPhysical

/-! Transfer a previously verified public output to the exact same newly
chosen integer record matrix used in §31.46. Each big denominator is charged
against that record's unchanged output precision. -/
namespace CP131.ActualDivision

open Paper7 Paper7.CopyCuts Paper7.PermissionMixedModels Paper7.PermissionMixedSource Paper7.FinitePrecision
open scoped BigOperators

variable {N K : ℕ} {Q J L T : Type} [Fintype J] [Field L] [Field T]
variable {C : Q → Port N K → Bool} (q : J → Q) (b : J → ℕ)

abbrev OutputIndex := (j : J) × Fin (b j)

def selectedEntry (M : Data (C := C) q b (fun _ => ℤ)) (t : OutputIndex b) (x : Port N K → Bool) : ℤ :=
  M t.1 (fun i => x i.val) ((fun i => x i.val), t.2)

private theorem flat_line (M : Data (C := C) q b (fun _ => ℤ)) (join : ∀ _ : J, ℚ →+* L)
    (weight : ∀ j, Fin (b j) → L) (φ : ℤ →+* L) (x : Port N K → Bool) :
    line q b (fun _ => ℤ) (fun _ => ℚ) (fun _ => Int.castRingHom ℚ) join weight M x =
      ∑ t : OutputIndex b, weight t.1 t.2 * φ (selectedEntry q b M t x) := by
  rw [Fintype.sum_sigma]
  simp [line, selectedEntry]

theorem word_error {p : ℕ} {new old : ℤ} (same : (new : Word p) = (old : Word p)) :
    (2 : ℤ)^p ∣ new - old := by
  have eq := (ZMod.intCast_eq_intCast_iff old new (2^p)).mp same.symm
  simpa using Int.modEq_iff_dvd.mp eq

/-- Supply an old integral lift with known public row, agreement of each
word at its real precision, and the same public pole normalizations. This
derives `Recoverable` for the chosen new matrix itself. -/
theorem transfer_public_poles (new old : Data (C := C) q b (fun _ => ℤ))
    (p : J → ℕ) (same : ∀ j x y, (new j x y : Word (p j)) = old j x y)
    (join : ∀ _ : J, ℚ →+* L) (weight : ∀ j, Fin (b j) → L) (φ : ℤ →+* L) (ψ : ℤ →+* T)
    (two : (2 : L) ≠ 0) (residue : (2 : T) = 0) (out : (Port N K → Bool) → ℤ)
    (row : ∀ x, φ (out x) = line q b (fun _ => ℤ) (fun _ => ℚ) (fun _ => Int.castRingHom ℚ) join weight old x)
    (a v : OutputIndex b → ℕ) (z : OutputIndex b → ℤ)
    (normalized : ∀ t, weight t.1 t.2 * (2 : L)^(a t) = (2 : L)^(v t) * φ (z t))
    (enough : ∀ t, a t + 1 ≤ v t + p t.1) :
    Recoverable φ ψ out (line q b (fun _ => ℤ) (fun _ => ℚ) (fun _ => Int.castRingHom ℚ) join weight new) := by
  apply Or.inr
  refine ⟨residue, ?_⟩
  intro x
  rw [row x, flat_line q b new join weight φ x, flat_line q b old join weight φ x]
  apply PermissionMixedPrecision.termwise φ (fun t : OutputIndex b => weight t.1 t.2) (fun t => p t.1)
    (selectedEntry q b new) (selectedEntry q b old) _ _ x
  · intro t
    exact PermissionMixedPrecision.exponent φ two _ _ _ _ (z t) (normalized t) (enough t)
  · intro t xx
    apply word_error
    exact same t.1 _ _

#print axioms word_error
#print axioms transfer_public_poles

end CP131.ActualDivision
