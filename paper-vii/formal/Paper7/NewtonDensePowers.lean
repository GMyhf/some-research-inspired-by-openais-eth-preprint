import Paper7.NewtonDenseBox
import Paper7.FiniteArithmeticMap
import Paper7.HomogeneousCompilation

/-! Each univariate falling power occupies one shared circuit wire. The
successor reuses the previous power and the original coordinate. -/

namespace Paper7.DenseNewton

open Paper7.TreeDescent Paper7.HomogeneousCompilation
open scoped BigOperators

abbrev RowWires (n : ℕ) := Unit ⊕ Fin (n+1)

/-- The previous row and its newly appended falling power. -/
def appendWire (n : ℕ) : RowWires (n+1) → Wire ℤ (RowWires n ⊕ Unit)
  | .inl _ => .inl (.inl (.inl ()))
  | .inr i => Fin.lastCases (.inl (.inr ()))
      (fun j => .inl (.inl (.inr j))) i

def fallingRow : (n : ℕ) → Circuit ℤ Unit (RowWires n)
  | 0 => .wiring (Sum.elim (fun _ => .inl ()) (fun _ => .inr 1))
  | n+1 =>
    let difference : Circuit ℤ (RowWires n) Unit :=
      .gate .add (.inl (.inl ())) (.inr (-(n:ℤ)))
    let last : Circuit ℤ (RowWires n) Unit := .wiring (fun _ => .inl (.inr (Fin.last n)))
    let next : Circuit ℤ (RowWires n) Unit :=
      .seq (.par last difference) (.gate .mul (.inl (.inl ())) (.inl (.inr ())))
    .seq (fallingRow n) (.seq (.par (.wiring Sum.inl) next) (.wiring (appendWire n)))

theorem fallingRow_gates (n : ℕ) : (fallingRow n).gates=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fallingRow, Circuit.gates, ih]; omega

theorem fallingRow_value [CommRing R] (φ : ℤ →+* R) (x : R) (n : ℕ) :
    (fallingRow n).evalMap φ (fun _ => x) (.inl ()) = x ∧
      ∀ k : Fin (n+1), (fallingRow n).evalMap φ (fun _ => x) (.inr k) =
        ∏ j ∈ Finset.range k.val, (x-(j:R)) := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro k
    have hz : k=0 := Fin.ext (by have := k.isLt; omega)
    subst k
    simp [fallingRow, Circuit.evalMap, Wire.evalMap]
  | succ n ih =>
    refine ⟨ih.1, ?_⟩
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [fallingRow, Circuit.evalMap, appendWire, Fin.lastCases_last, Wire.evalMap,
        Sum.elim_inl, Sum.elim_inr, Op.eval, ih.1, ih.2, Fin.val_last, Finset.prod_range_succ,
        map_neg, map_natCast, sub_eq_add_neg]
    · simpa only [fallingRow, Circuit.evalMap, appendWire, Fin.lastCases_castSucc, Wire.evalMap,
        Sum.elim_inl] using ih.2 j

@[reducible] def Pins : (r : ℕ) → (Fin r → ℕ) → Type
  | 0, _ => Empty
  | r+1, n => Fin (n 0+1) ⊕ Pins r (fun i => n i.succ)

def pin : (r : ℕ) → (n : Fin r → ℕ) → (i : Fin r) → Fin (n i+1) → Pins r n
  | 0, _, i => Fin.elim0 i
  | r+1, n, i => Fin.cases Sum.inl (fun j k => Sum.inr (pin r (fun i => n i.succ) j k)) i

def panels : (r : ℕ) → (n : Fin r → ℕ) → Circuit ℤ (Fin r) (Pins r n)
  | 0, _ => .wiring Empty.elim
  | r+1, n =>
    let first := Circuit.seq (.wiring (fun _ : Unit => .inl (0:Fin (r+1))))
      (.seq (fallingRow (n 0)) (.wiring (fun i : Fin (n 0+1) => .inl (.inr i))))
    let rest := Circuit.seq (.wiring (fun i : Fin r => .inl i.succ))
      (panels r (fun i => n i.succ))
    .par first rest

theorem panels_gates (r : ℕ) (n : Fin r → ℕ) :
    (panels r n).gates=2*∑ i, n i := by
  induction r with
  | zero => simp [panels, Circuit.gates]
  | succ r ih => simp [panels, Circuit.gates, fallingRow_gates, ih, Fin.sum_univ_succ, Nat.mul_add]

theorem panels_value [CommRing R] (φ : ℤ →+* R) (r : ℕ) (n : Fin r → ℕ) (x : Fin r → R)
    (i : Fin r) (k : Fin (n i+1)) :
    (panels r n).evalMap φ x (pin r n i k) = ∏ j ∈ Finset.range k.val, (x i - (j:R)) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    induction i using Fin.cases with
    | zero => exact (fallingRow_value φ (x 0) _).2 k
    | succ i => exact ih (fun j => n j.succ) (fun j => x j.succ) i k

end Paper7.DenseNewton

#print axioms Paper7.DenseNewton.panels_gates
#print axioms Paper7.DenseNewton.panels_value
