import Paper7.AlgebraSignalNetwork
import Paper7.AlgebraEuclideanWidthSupport

/-! Coefficient-array statement of the cited Euclidean price theorem, its
placement lemmas and its fixed-format spectral sublevel theorem. All input
laws range over arbitrary tensors. The field and the physical Hilbert space
are fixed outside every placement and every finite summand. -/

noncomputable section

namespace Paper7.CitedEuclidean

open SignalPrice MeasureTheory
open scoped BigOperators Classical

variable {I J : Type}

abbrev Coeff (K : Type*) (A : Format I) := Labels A → K

def localImage {K : Type*} [CommSemiring K] [Fintype I] {A B : Format I}
    (f : ∀ i, (A i).ix → (B i).ix → K) (T : Coeff K A) : Coeff K B :=
  fun y => ∑ x, T x * ∏ i, f i (x i) (y i)

def tensorProduct {K : Type*} [Mul K] {A B : Format I}
    (T : Coeff K A) (U : Coeff K B) : Coeff K (fun i => pair (A i) (B i)) :=
  fun z => T (fun i => (z i).1) * U (fun i => (z i).2)

def push {K M N : Type*} [Fintype M] [AddCommMonoid K] (f : M → N) (T : M → K) (n : N) : K :=
  ∑ m, if f m = n then T m else 0

def blockSum {K : Type*} [AddCommMonoid K] [Fintype I] {A B : Format I}
    (T : Coeff K A) (U : Coeff K B) : Coeff K (fun i => disjoint (A i) (B i)) :=
  fun z => push (fun a i => Sum.inl (a i)) T z + push (fun b i => Sum.inr (b i)) U z

/-- Matrix presentation of one normalized Strassen point. The ordinary-sum
and Zariski facts are the separate general fixed-coefficient lemmas
SiteTensor.ordinary_sum_value_le and SiteTensor.coeffValue_le_of_mem_closure. -/
structure Point (K : Type*) [Field K] (I : Type) [Fintype I] where
  value : (A : Format I) → Coeff K A → ℝ
  nonneg : ∀ A T, 0 ≤ value A T
  zero : ∀ A, value A 0 = 0
  one_le : ∀ A T, T ≠ 0 → 1 ≤ value A T
  unit : value (fun _ => trivial) (fun _ => 1) = 1
  restrict : ∀ {A B} (f : ∀ i, (A i).ix → (B i).ix → K) (T : Coeff K A),
    value B (localImage f T) ≤ value A T
  product : ∀ {A B : Format I} (T : Coeff K A) (U : Coeff K B),
    value _ (tensorProduct T U) = value _ T * value _ U
  blocks : ∀ {A B : Format I} (T : Coeff K A) (U : Coeff K B),
    value _ (blockSum T U) = value _ T + value _ U
  ordinary : ∀ (A : Format I) {J : Type} [Fintype J] (T : J → Coeff K A),
    value A (∑ j, T j) ≤ ∑ j, value A (T j)
  sublevel : ∀ (A : Format I) {D : Set (Coeff K A)} {T : Coeff K A} {b : ℝ},
    0 ≤ b → EuclideanCuts.Border D T → (∀ Z ∈ D, value A Z ≤ b) → value A T ≤ b

def fiberAxes [Fintype I] (A : Format I) (σ : I → J) : Format J :=
  fun j => ⟨(i : I) → σ i = j → (A i).ix, inferInstance⟩

def group [Fintype I] {K : Type*} (A : Format I) (σ : I → J) (T : Coeff K A) :
    Coeff K (fiberAxes A σ) := fun z => T (fun i => z (σ i) i rfl)

/-- The curried fiber used by the original network and the subtype fiber
used by SiteTensor.Raw.group carry exactly the same local labels. -/
def fiberEquiv [Fintype I] (A : Format I) (σ : I → J) (j : J) :
    (fiberAxes A σ j).ix ≃ ((i : {i // σ i = j}) → (A i.val).ix) where
  toFun f i := f i.val i.property
  invFun f i h := f ⟨i,h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def productAxes [Fintype J] (A : J → Format I) : Format I :=
  fun i => ⟨(j : J) → (A j i).ix, inferInstance⟩

def finiteProduct {K : Type*} [CommMonoid K] [Fintype J]
    (A : J → Format I) (T : (j : J) → Coeff K (A j)) : Coeff K (productAxes A) :=
  fun z => ∏ j, T j (fun i => z i j)

def finAxis (q : ℕ) : Axis := ⟨Fin q, inferInstance⟩

def wire {K : Type*} [Zero K] [One K] (q : ℕ) : Coeff K (fun _ : Bool => finAxis q) :=
  fun z => if z false = z true then 1 else 0

def shared {K : Type*} [Zero K] [One K] [DecidableEq I] (A : Axis) (U : Finset I) :
    Coeff K (ports A U) :=
  fun z => if ∃ a : A.ix, ∀ (i : I) (h : i ∈ U), z i h = a then 1 else 0

/-- The width formula uses orthonormal coordinates in the actual finite span.
The spanning hypothesis specifies precisely the Gaussian in Theorem 1.1.
Taking a zero-dimensional span is allowed. -/
structure Width (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  value : Finset H → ℝ
  gaussian {D : Type*} [Fintype D] (L : EuclideanSpace ℝ D →ₗᵢ[ℝ] H)
    (S : Finset (EuclideanSpace ℝ D)) (nonempty : S.Nonempty)
    (spans : Submodule.span ℝ (S : Set (EuclideanSpace ℝ D)) = ⊤) :
    value (S.image L) = Real.sqrt (2 * Real.pi) *
      ∫ z, S.sup' nonempty (fun s => inner ℝ (WithLp.toLp 2 z) s) ∂EuclideanGaussian.law D

/-- One assignment from Euclidean prices, Theorem 1.1. Its derived general
transport, local monotonicity and independent product laws are the cited
SpectralPlacementPrices and Hierarchy.WirePrice lemmas. -/
structure Placed (K H : Type*) [Field K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  width : Width H
  price {I : Type} [Fintype I] (x : I → H) (A : Format I) (T : Coeff K A) : ℝ
  zero {I : Type} [Fintype I] (x : I → H) (A : Format I) : price x A 0 = 0
  collapsed {I : Type} [Fintype I] (a : H) (A : Format I) (T : Coeff K A) :
    price (fun _ => a) A T = 0
  regroup {I J : Type} [Fintype I] [Fintype J] (x : J → H) (σ : I → J)
    (A : Format I) (T : Coeff K A) : price (x ∘ σ) A T = price x _ (group A σ T)
  pairWire (x : Bool → H) (q : ℕ) :
    price x _ (wire (K := K) q) = dist (x false) (x true) * EuclideanCuts.logDim q
  sharedLabel {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (x : I → H)
    (A : Axis) (U : Finset I) (labels : 0 < Fintype.card A.ix) (occupied : U.Nonempty) :
    price x _ (shared (K := K) A U) =
      width.value (U.image x) * EuclideanCuts.logDim (Fintype.card A.ix)
  diam_le {I : Type} [Fintype I] [Nonempty I] (x : I → H) (i j : I) :
    dist (x i) (x j) ≤ width.value (Finset.univ.image x)
  normalized {I : Type} [Fintype I] (x : I → H) (varies : ∃ i j, x i ≠ x j) :
    ∃ φ : Point K I, ∀ (A : Format I) (T : Coeff K A), T ≠ 0 →
      price x A T = width.value (Finset.univ.image x) * Real.logb 2 (φ.value A T)
  transport {I : Type} [Fintype I] (x y : I → H) (A : Format I) (T : Coeff K A) :
    dist (price x A T) (price y A T) ≤ ∑ i, dist (x i) (y i) * EuclideanCuts.logDim (Fintype.card (A i).ix)
  monotone {I : Type} [Fintype I] [Nonempty I] (x : I → H) {A B : Format I}
    (f : ∀ i, (A i).ix → (B i).ix → K) (T : Coeff K A) :
    price x B (localImage f T) ≤ price x A T
  independent {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (x : I → H)
    (A : J → Format I) (T : (j : J) → Coeff K (A j)) (nonzero : ∀ j, T j ≠ 0) :
    price x _ (finiteProduct A T) = ∑ j, price x (A j) (T j)
  congruent {I : Type} [Fintype I] (x y : I → H) (A : Format I)
    (T : Coeff K A) (nonzero : T ≠ 0) (same : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    price x A T = price y A T
  homogeneous {I : Type} [Fintype I] (x : I → H) (t : ℝ) (ht : 0 ≤ t)
    (A : Format I) (T : Coeff K A) (nonzero : T ≠ 0) :
    price (fun i => t • x i) A T = t * price x A T

/-- The zero-source convention used by Paper VII. -/
def height {K H : Type*} [Field K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Placed K H) [Fintype I] (x : I → H) (A : Format I) (T : Coeff K A) : WithBot ℝ :=
  if T = 0 then ⊥ else ↑(P.price x A T)

#print axioms fiberEquiv
#print axioms height

end Paper7.CitedEuclidean
