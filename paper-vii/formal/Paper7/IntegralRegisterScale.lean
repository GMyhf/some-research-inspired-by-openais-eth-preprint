import Paper7.IntegralSharedCircuit
import Paper7.NativeIntegralCriterion

/-! A scale is attached to each actual register. The conditions inspect
the coefficients and references of the original shared program. -/

namespace Paper7.IntegralShared

open SharedCircuit NativeIntegral MvPolynomial

variable {I : Type*}

def Gate.scaled {n : ℕ} (a : ℤ) (old : Fin n → ℤ) : Gate I ℚ n → Gate I ℚ n
  | .input i => .input i
  | .constant c => .constant ((2 : ℚ)^(-a)*c)
  | .linear c d i j => .linear ((2 : ℚ)^(old i-a)*c) ((2 : ℚ)^(old j-a)*d) i j
  | .product c i j => .product ((2 : ℚ)^(old i+old j-a)*c) i j

def scaled : {n : ℕ} → Program (Gate I ℚ) n → (Fin n → ℤ) → Program (Gate I ℚ) n
  | _, .empty, _ => .empty
  | _, .push p g, a => .push (scaled p (a ∘ Fin.succ)) (g.scaled (a 0) (a ∘ Fin.succ))

def Gate.Legal {n : ℕ} (a : ℤ) (old : Fin n → ℤ) : Gate I ℚ n → Prop
  | .input _ => a = 0
  | .constant c => (2 : ℚ)^(-a)*c ∈ O
  | .linear c d i j =>
      (c ≠ 0 → 0 ≤ padicValRat 2 c+old i-a) ∧
      (d ≠ 0 → 0 ≤ padicValRat 2 d+old j-a)
  | .product c i j => c ≠ 0 → 0 ≤ padicValRat 2 c+old i+old j-a

def Legal : {n : ℕ} → Program (Gate I ℚ) n → (Fin n → ℤ) → Prop
  | _, .empty, _ => True
  | _, .push p g, a => Legal p (a ∘ Fin.succ) ∧ g.Legal (a 0) (a ∘ Fin.succ)

def Gate.Integral {n : ℕ} : Gate I ℚ n → Prop
  | .input _ => True
  | .constant c => c ∈ O
  | .linear c d _ _ => c ∈ O ∧ d ∈ O
  | .product c _ _ => c ∈ O

def Integral : {n : ℕ} → Program (Gate I ℚ) n → Prop
  | _, .empty => True
  | _, .push p g => Integral p ∧ g.Integral

theorem scaled_integral {n : ℕ} (p : Program (Gate I ℚ) n) (a : Fin n → ℤ)
    (h : Legal p a) : Integral (scaled p a) := by
  induction p with
  | empty => trivial
  | push p g ih =>
    refine ⟨ih _ h.1,?_⟩
    cases g with
    | input => trivial
    | constant c => exact h.2
    | linear c d i j =>
      exact ⟨scaled_mem _ (fun hn => by have hh := h.2.1 hn; omega),
        scaled_mem _ (fun hn => by have hh := h.2.2 hn; omega)⟩
    | product c i j => exact scaled_mem _ (fun hn => by have hh := h.2 hn; omega)

def Gate.lift {n : ℕ} (g : Gate I ℚ n) (h : g.Integral) : Gate I O n :=
  match g with
  | .input i => .input i
  | .constant c => .constant ⟨c,h⟩
  | .linear c d i j => .linear ⟨c,h.1⟩ ⟨d,h.2⟩ i j
  | .product c i j => .product ⟨c,h⟩ i j

def lift : {n : ℕ} → (p : Program (Gate I ℚ) n) → Integral p → Program (Gate I O) n
  | _, .empty, _ => .empty
  | _, .push p g, h => .push (lift p h.1) (g.lift h.2)

theorem lift_map {n : ℕ} (p : Program (Gate I ℚ) n) (h : Integral p) :
    map O.subtype (lift p h) = p := by
  induction p with
  | empty => rfl
  | push p g ih =>
    change Program.push (map O.subtype (lift p h.1)) ((g.lift h.2).map O.subtype) = _
    rw [ih]
    congr 1
    cases g <;> rfl

theorem linear_factor (a b : ℤ) (c : ℚ) :
    ((2 : ℚ)^(b-a)*c)*(2 : ℚ)^(-b) = (2 : ℚ)^(-a)*c := by
  calc
    _ = ((2 : ℚ)^(b-a)*(2 : ℚ)^(-b))*c := by ring
    _ = (2 : ℚ)^((b-a)+(-b))*c := by rw [←zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    _ = _ := by congr 2; omega

theorem product_factor (a b d : ℤ) (c : ℚ) :
    ((2 : ℚ)^(b+d-a)*c)*((2 : ℚ)^(-b)*(2 : ℚ)^(-d)) = (2 : ℚ)^(-a)*c := by
  calc
    _ = ((2 : ℚ)^(b+d-a)*((2 : ℚ)^(-b)*(2 : ℚ)^(-d)))*c := by ring
    _ = (2 : ℚ)^((b+d-a)+((-b)+(-d)))*c := by
      rw [←zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),←zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    _ = _ := by congr 2; omega

theorem scaled_polynomial {n : ℕ} (p : Program (Gate I ℚ) n) (a : Fin n → ℤ)
    (h : Legal p a) (i : Fin n) :
    polynomial (scaled p a) i = C ((2 : ℚ)^(-a i))*polynomial p i := by
  induction p with
  | empty => exact Fin.elim0 i
  | @push n p g ih =>
    refine Fin.cases ?_ (fun j => ih _ h.1 j) i
    cases g with
    | input j =>
      have ha : a 0 = 0 := h.2
      simp [polynomial,scaled,map,values,Program.run,Gate.scaled,Gate.map,Gate.value,ha]
    | constant c =>
      change C ((2 : ℚ)^(-a 0)*c) = C ((2 : ℚ)^(-a 0))*C c
      exact map_mul C _ _
    | linear c d j k =>
      change C ((2 : ℚ)^(a j.succ-a 0)*c)*polynomial (scaled p (a ∘ Fin.succ)) j+
        C ((2 : ℚ)^(a k.succ-a 0)*d)*polynomial (scaled p (a ∘ Fin.succ)) k =
        C ((2 : ℚ)^(-a 0))*(C c*polynomial p j+C d*polynomial p k)
      rw [ih _ h.1 j,ih _ h.1 k]
      dsimp only [Function.comp_apply]
      rw [←mul_assoc,←map_mul,linear_factor,←mul_assoc,←map_mul,linear_factor]
      simp only [map_mul]
      ring
    | product c j k =>
      change C ((2 : ℚ)^(a j.succ+a k.succ-a 0)*c)*
        (polynomial (scaled p (a ∘ Fin.succ)) j*polynomial (scaled p (a ∘ Fin.succ)) k) =
        C ((2 : ℚ)^(-a 0))*(C c*(polynomial p j*polynomial p k))
      rw [ih _ h.1 j,ih _ h.1 k]
      dsimp only [Function.comp_apply]
      calc
        _ = C (((2 : ℚ)^(a j.succ+a k.succ-a 0)*c)*
            ((2 : ℚ)^(-a j.succ)*(2 : ℚ)^(-a k.succ)))*
            (polynomial p j*polynomial p k) := by simp only [map_mul]; ring
        _ = _ := by rw [product_factor,map_mul]; ring

noncomputable def integralScaled {n : ℕ} (p : Program (Gate I ℚ) n)
    (a : Fin n → ℤ) (h : Legal p a) : Program (Gate I O) n :=
  lift (scaled p a) (scaled_integral p a h)

theorem output_scale_zero {n : ℕ} (p : Program (Gate I ℚ) n) (a : Fin n → ℤ)
    (h : Legal p a) (i : Fin n) (hi : a i = 0) :
    MvPolynomial.map O.subtype (polynomial (integralScaled p a h) i) = polynomial p i := by
  rw [←polynomial_naturality,integralScaled,lift_map,scaled_polynomial p a h i,hi]
  simp

end Paper7.IntegralShared

#print axioms Paper7.IntegralShared.scaled_integral
#print axioms Paper7.IntegralShared.scaled_polynomial
#print axioms Paper7.IntegralShared.output_scale_zero
