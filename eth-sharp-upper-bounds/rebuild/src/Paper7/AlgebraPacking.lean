import Paper7.AlgebraUnramified
import Paper7.AlgebraTriangle

/-! Matching protocols on the mixed quotient, using one pair of monomials per
symbol and address. The proof computes nonvanishing in the polynomial
quotient. -/

namespace Paper7.AlgebraCapacity

open Polynomial
open scoped Polynomial BigOperators

variable {D K : Type*} [CommRing D] [Field K]

/-- No restriction is placed on the value of a true diagonal entry except nonzero. -/
def EqualityTable (R : Type*) [CommRing R] (n h : ℕ) : Prop :=
  ∃ (L : Fin n → Fin h → R) (B : Fin h → Fin n → R),
    (∀ i j, i ≠ j → cutValue L B i j = 0) ∧ ∀ i, cutValue L B i i ≠ 0

/-- The entries strictly above the diagonal may be arbitrary. -/
def TriangularTable (R : Type*) [CommRing R] (n h : ℕ) : Prop :=
  ∃ (L : Fin n → Fin h → R) (B : Fin h → Fin n → R),
    (∀ i j, j < i → cutValue L B i j = 0) ∧ ∀ i, cutValue L B i i ≠ 0

def UnitEqualityTable (R : Type*) [CommRing R] (n h : ℕ) : Prop :=
  ∃ (L : Fin n → Fin h → R) (B : Fin h → Fin n → R),
    (∀ i j, i ≠ j → cutValue L B i j = 0) ∧ ∀ i, IsUnit (cutValue L B i i)

noncomputable def jetMonomial (D : Type*) [CommRing D] (ell i j : ℕ) : Jet D ell :=
  AdjoinRoot.mk _ (monomial j ((2 : D) ^ i))

theorem jetMonomial_mul (ell i j a b : ℕ) :
    jetMonomial D ell i j * jetMonomial D ell a b = jetMonomial D ell (i+a) (j+b) := by
  simp only [jetMonomial, ← map_mul, Polynomial.monomial_mul_monomial, pow_add]

theorem jetMonomial_ne_zero_iff {p : ℕ} (w : CoefficientWord D K p) (ell i j : ℕ) :
    jetMonomial D ell i j ≠ 0 ↔ i < p ∧ j < ell := by
  rw [jetMonomial, ne_eq, AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff]
  constructor
  · intro hn
    by_contra h
    apply hn
    intro m hm
    by_cases hi : p ≤ i
    · simp [pow_eq_zero_of_le hi w.truncates]
    · have hh : j ≠ m := by omega
      simp [Polynomial.coeff_monomial, hh]
  · rintro ⟨hi,hj⟩ hz
    have h := hz j hj
    simp at h
    exact w.lastNonzero (pow_eq_zero_of_le (by omega) h)

/-- All finite tables supported at the chosen private addresses can be
assembled into one h-address protocol. -/
theorem gated {R I : Type*} [CommRing R] {h : ℕ} (owner : I → Fin h)
    (l r : I → R) :
    ∃ (L : I → Fin h → R) (B : Fin h → I → R), ∀ x y,
      cutValue L B x y = if owner x = owner y then l x * r y else 0 := by
  classical
  let L x (s : Fin h) := if s = owner x then l x else 0
  let B (s : Fin h) y := if s = owner y then r y else 0
  refine ⟨L, B, fun x y => ?_⟩
  by_cases he : owner x = owner y <;> simp [cutValue, L, B, ite_mul, mul_ite, he, Ne.symm]

/-- The anti-diagonal of the p-by-ell exponent rectangle packs min(p,ell)
mutually orthogonal nonzero products in one slot. -/
theorem jet_equality_construct {p ell n h : ℕ} (w : CoefficientWord D K p)
    (hn : n ≤ h * min p ell) : EqualityTable (Jet D ell) n h := by
  let d := min p ell
  let e (i : Fin n) : Fin h × Fin d := finProdFinEquiv.symm (Fin.castLE hn i)
  have hej : Function.Injective e := fun _ _ hh =>
    Fin.ext (congrArg (fun z : Fin (h*d) => z.val) (finProdFinEquiv.symm.injective hh))
  let l (i : Fin n) := jetMonomial D ell (e i).2.val (d-1-(e i).2.val)
  let r (i : Fin n) := jetMonomial D ell (p-1-(e i).2.val) (ell-d+(e i).2.val)
  obtain ⟨L,B,hgate⟩ := gated (fun i => (e i).1) l r
  have hprod (i j : Fin n) : l i * r j ≠ 0 ↔ (e i).2 = (e j).2 := by
    dsimp only [l, r]
    rw [jetMonomial_mul, jetMonomial_ne_zero_iff w, Fin.ext_iff]
    have hi := (e i).2.isLt
    have hj := (e j).2.isLt
    have hdp : d ≤ p := Nat.min_le_left _ _
    have hdl : d ≤ ell := Nat.min_le_right _ _
    omega
  refine ⟨L,B,?_,?_⟩
  · intro i j hij
    rw [hgate]
    split_ifs with ha
    · by_contra hh
      exact hij (hej (Prod.ext ha ((hprod i j).mp hh)))
    · rfl
  · intro i
    simpa [hgate] using (hprod i i).mpr rfl

private theorem orderedPair {a b : ℕ} {x y : Fin a × Fin b} (hx : x.1 ≤ y.1) (hy : x.2 ≤ y.2) :
    finProdFinEquiv x ≤ finProdFinEquiv y :=
  Nat.add_le_add hy (Nat.mul_le_mul_left b hx)

/-- All p ell pairs form a triangular table; a nonzero row-column product
forces coordinatewise precedence. Rank encoding propagates that precedence
to the displayed order, including across disjoint addresses. -/
theorem jet_triangular_construct {p ell n h : ℕ} (w : CoefficientWord D K p)
    (hn : n ≤ h * (p * ell)) : TriangularTable (Jet D ell) n h := by
  let e (i : Fin n) : Fin h × Fin (p*ell) := finProdFinEquiv.symm (Fin.castLE hn i)
  let b (i : Fin n) : Fin p × Fin ell := finProdFinEquiv.symm (e i).2
  let l (i : Fin n) := jetMonomial D ell (b i).1.val (b i).2.val
  let r (i : Fin n) := jetMonomial D ell (p-1-(b i).1.val) (ell-1-(b i).2.val)
  obtain ⟨L,B,hgate⟩ := gated (fun i => (e i).1) l r
  have hprod (i j : Fin n) : l i * r j ≠ 0 ↔ (b i).1 ≤ (b j).1 ∧ (b i).2 ≤ (b j).2 := by
    dsimp only [l, r]
    rw [jetMonomial_mul, jetMonomial_ne_zero_iff w]
    change _ ↔ (b i).1.val ≤ (b j).1.val ∧ (b i).2.val ≤ (b j).2.val
    have h1 := (b j).1.isLt
    have h2 := (b j).2.isLt
    omega
  refine ⟨L,B,?_,?_⟩
  · intro i j hji
    rw [hgate]
    split_ifs with ha
    · by_contra hh
      obtain ⟨h1,h2⟩ := (hprod i j).mp hh
      have hflat : (e i).2 ≤ (e j).2 := by
        simpa only [b, Equiv.apply_symm_apply] using (orderedPair (x := b i) (y := b j) h1 h2)
      have hfull := orderedPair (x := e i) (y := e j) ha.le hflat
      have hij : i ≤ j := by simpa only [e, Equiv.apply_symm_apply] using hfull
      exact (not_le_of_gt hji) hij
    · rfl
  · intro i
    simpa [hgate] using (hprod i i).mpr ⟨le_rfl,le_rfl⟩

theorem unit_equality_construct {R : Type*} [CommRing R] {n h : ℕ} (hn : n ≤ h) :
    UnitEqualityTable R n h := by
  let e := Fin.castLE hn
  obtain ⟨L,B,hgate⟩ := gated e (fun _ => (1 : R)) (fun _ => (1 : R))
  refine ⟨L,B,?_,?_⟩
  · intro i j hij
    have h : e i ≠ e j := fun hh => hij (Fin.ext (congrArg (fun z : Fin h => z.val) hh))
    simp [hgate, h]
  · intro i
    simp [hgate]

#print axioms gated
#print axioms jetMonomial_mul
#print axioms jetMonomial_ne_zero_iff
#print axioms jet_equality_construct
#print axioms jet_triangular_construct
#print axioms unit_equality_construct

end Paper7.AlgebraCapacity
