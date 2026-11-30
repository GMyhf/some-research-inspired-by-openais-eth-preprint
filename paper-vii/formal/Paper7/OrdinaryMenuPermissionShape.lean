import Paper7.OrdinaryMenuPermissionLengths
import Paper7.AlgebraPrintedCopies

/-! The two integer square bounds enclose exactly the original real
ceiling of a squared binary logarithm. This gives an exact public
integer test for a genuine unheaded permission file of every order. -/
namespace Paper7.OrdinaryMenuPermissionShape

def lower (n : ℕ) := Nat.clog 2 (n+2) - 1

theorem monotone : Monotone lower := by
  intro i j hij
  exact Nat.sub_le_sub_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hij 2)) 1

theorem bounds (n : ℕ) :
    (lower n)^2 ≤ PhysicalCells.printedK n ∧ PhysicalCells.printedK n ≤ (lower n+1)^2 := by
  let x : ℝ := Real.logb 2 (n+2 : ℕ)
  have ceil_x : ⌈x⌉₊ = Nat.clog 2 (n+2) := Real.natCeil_logb_natCast 2 (n+2)
  have pos : 0 < x := Real.logb_pos (by norm_num) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have cp : 0 < ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr pos
  have ch : lower n+1 = ⌈x⌉₊ := by
    unfold lower
    rw [←ceil_x]
    omega
  have bot : (lower n : ℝ) ≤ x := by
    have hx := Nat.ceil_lt_add_one pos.le
    rw [←ch,Nat.cast_add,Nat.cast_one] at hx
    linarith
  have top : x ≤ ((lower n+1:ℕ):ℝ) := ch ▸ Nat.le_ceil x
  have b2 := (sq_le_sq₀ (Nat.cast_nonneg (lower n)) pos.le).mpr bot
  have t2 := (sq_le_sq₀ pos.le (Nat.cast_nonneg (lower n+1))).mpr top
  constructor
  · have bound := b2.trans (Nat.le_ceil (x^2))
    change (lower n)^2 ≤ ⌈x^2⌉₊
    exact_mod_cast bound
  · change ⌈x^2⌉₊ ≤ (lower n + 1)^2
    apply Nat.ceil_le.mpr
    exact_mod_cast t2

noncomputable def length_ (n : ℕ) := n^2 * (PhysicalCells.printedK n + 1)
def Fits (length n k : ℕ) := 0<n ∧ (lower n)^2 ≤ k ∧ k ≤ (lower n+1)^2 ∧ n^2*(k+1)=length

instance (l n k : ℕ) : Decidable (Fits l n k) := by
  unfold Fits
  infer_instance

theorem fits (n : ℕ) (positive : 0 < n) : Fits (length_ n) n (PhysicalCells.printedK n) :=
  ⟨positive,(bounds n).1,(bounds n).2,rfl⟩

theorem exact_ {n : ℕ} (pos : 0 < n) (i j : ℕ) :
    Fits (length_ n) i j ↔ i=n ∧ j=PhysicalCells.printedK n := by
  constructor
  · rintro ⟨ip, lo, up, eq_⟩
    exact OrdinaryMenuPermissionLengths.unique monotone ip pos lo up (bounds n).1 (bounds n).2 eq_
  · rintro ⟨rfl,rfl⟩
    exact fits _ pos

theorem in_range {n : ℕ} (pos : 0 < n) :
    n < length_ n+1 ∧ PhysicalCells.printedK n < length_ n+1 := by
  have sq : n ≤ n^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right n pos
  have kpos : 0 < n^2 := Nat.pow_pos pos
  constructor
  · exact Nat.lt_succ_of_le (sq.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · exact Nat.lt_succ_of_le ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ kpos))

#print axioms exact_
#print axioms in_range
end Paper7.OrdinaryMenuPermissionShape
