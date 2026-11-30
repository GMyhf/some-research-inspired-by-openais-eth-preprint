import Paper7.FinitePrecisionSmithDiagonal

/-! Exact coefficient-wise solution fibres for the computed square Smith form. -/

namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix
open AlgebraCapacity

variable {p n : ℕ}

noncomputable def rhs (B : Rect p n n) (b : Fin n → Word p) :=
  (canonical B).form.outerInv *ᵥ b

def Compatible (B : Rect p n n) (b : Fin n → Word p) : Prop :=
  ∀ i, (canonical B).exponent i ≤ order (rhs B b i)

noncomputable def fixedCoord (B : Rect p n n) (b : Fin n → Word p) (i : Fin (canonical B).form.k) :=
  shift ((canonical B).exponent i) (rhs B b i)

noncomputable def freedom (B : Rect p n n) (i : Fin (canonical B).form.k) : Word p :=
  (2 : Word p)^(p-(canonical B).exponent i)

noncomputable def parameter (B : Rect p n n) (b : Fin n → Word p) (t : Fin (canonical B).form.k → Word p) :=
  (canonical B).form.innerInv *ᵥ (fun i => fixedCoord B b i + freedom B i*t i)

private theorem expand (B : Rect p n n) (x : Fin n → Word p) :
    B *ᵥ x = (canonical B).form.outer *ᵥ (Matrix.diagonal (canonical B).form.weight *ᵥ ((canonical B).form.inner *ᵥ x)) := by
  let C := canonical B
  calc
    _ = (C.form.outer * Matrix.diagonal C.form.weight * C.form.inner) *ᵥ x :=
      congrArg (fun A : Rect p n n => A *ᵥ x) C.form.full_decomposition
    _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem transformed (B : Rect p n n) (b x : Fin n → Word p) :
    B *ᵥ x = b ↔ ∀ i, (2 : Word p)^(canonical B).exponent i * ((canonical B).form.inner *ᵥ x) i = rhs B b i := by
  let C := canonical B
  constructor
  · intro same i
    have e := congrArg (fun y => C.form.outerInv *ᵥ y) same
    rw [expand] at e
    change C.form.outerInv *ᵥ (C.form.outer *ᵥ _) = _ at e
    rw [Matrix.mulVec_mulVec,C.form.outer_left_inverse,Matrix.one_mulVec] at e
    rw [←(canonical B).diagonal i]
    exact (by simpa only [Matrix.mulVec_diagonal] using congrFun e i)
  · intro same
    have h : Matrix.diagonal C.form.weight *ᵥ (C.form.inner *ᵥ x) = rhs B b := by
      funext i
      rw [Matrix.mulVec_diagonal,C.diagonal]
      exact same i
    rw [expand]
    change C.form.outer *ᵥ _ = b
    rw [h]
    change C.form.outer *ᵥ (C.form.outerInv *ᵥ b) = b
    rw [Matrix.mulVec_mulVec,square_outer,Matrix.one_mulVec]

theorem all_parameters (B : Rect p n n) (b : Fin n → Word p) (ok : Compatible B b)
    (t : Fin (canonical B).form.k → Word p) : B *ᵥ parameter B b t = b := by
  let C := canonical B
  apply (transformed B b _).mpr
  intro i
  change (2 : Word p)^C.exponent i * (C.form.inner *ᵥ (C.form.innerInv *ᵥ _)) i = _
  rw [Matrix.mulVec_mulVec,C.form.inner_right_inverse,Matrix.one_mulVec]
  exact (coordinate_fiber (C.bounded i) _ _ _ (power_shift _ _ (ok i))).mpr ⟨t i,rfl⟩

theorem solutions_exist (B : Rect p n n) (b : Fin n → Word p) :
    (∃ x, B *ᵥ x = b) ↔ Compatible B b := by
  constructor
  · rintro ⟨x,hx⟩ i
    exact (power_dvd_word ((canonical B).bounded i) _).mp
      ⟨_,((transformed B b x).mp hx i).symm⟩
  · intro ok
    exact ⟨parameter B b 0,all_parameters B b ok 0⟩

theorem fiber (B : Rect p n n) (b x : Fin n → Word p) (ok : Compatible B b) :
    B *ᵥ x = b ↔ ∃ t, parameter B b t = x := by
  let C := canonical B
  constructor
  · intro hx
    have h (i) := (coordinate_fiber (C.bounded i) _ (fixedCoord B b i) _ (power_shift _ _ (ok i))).mp
      ((transformed B b x).mp hx i)
    choose t ht using h
    refine ⟨t,?_⟩
    have e : (fun i => fixedCoord B b i + freedom B i*t i) = C.form.inner *ᵥ x :=
      funext fun i => (ht i).symm
    change C.form.innerInv *ᵥ _ = x
    rw [e,Matrix.mulVec_mulVec,square_inner,Matrix.one_mulVec]
  · rintro ⟨t,rfl⟩
    exact all_parameters B b ok t

theorem nonlinear_readout {Y : Type*} (B : Rect p n n) (b : Fin n → Word p)
    (ok : Compatible B b) (f : (Fin n → Word p) → Y) :
    (∀ x, B *ᵥ x=b → f x = f (parameter B b 0)) ↔
    ∀ t, f (parameter B b t) = f (parameter B b 0) := by
  constructor
  · exact fun h t => h _ (all_parameters B b ok t)
  · intro h x hx
    obtain ⟨t,rfl⟩ := (fiber B b x ok).mp hx
    exact h t

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.solutions_exist
#print axioms Paper7.FinitePrecision.SmithDigits.fiber
#print axioms Paper7.FinitePrecision.SmithDigits.nonlinear_readout
