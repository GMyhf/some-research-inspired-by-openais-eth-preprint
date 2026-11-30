import Paper7.EuclideanPlacedPrices

/-! Literal coefficient arrays of the full and partial diagonals in the
fixed reference. The external normalized point is on an actual set of
distinct physical points. Its general algebraic pullback and dimension law
do not refer to a Paper VII computation, graph, circuit or mask table. -/

noncomputable section

namespace Paper7.CitedEuclidean

open SignalPrice EuclideanCuts
open scoped BigOperators Classical

variable {I J : Type} {K : Type*} [Field K]

def rawDiagonal (I : Type) (A : Axis) : Coeff K (fun _ : I => A) :=
  fun x => ∑ a : A.ix, if x = fun _ => a then 1 else 0

def rawMask [DecidableEq I] (A : Axis) (U : Finset I) : Coeff K (ports A U) :=
  fun x => ∑ a : A.ix, if x = fun _ _ => a then 1 else 0

private theorem indicator_eq {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q} (h : P ↔ Q) :
    @ite K P dP 1 0 = @ite K Q dQ 1 0 := by
  by_cases p : P
  · rw [if_pos p, if_pos (h.mp p)]
  · rw [if_neg p, if_neg (fun q => p (h.mpr q))]

theorem rawMask_shared [DecidableEq I] (A : Axis) (U : Finset I) (nonempty : U.Nonempty) :
    rawMask (K := K) A U = shared A U := by
  obtain ⟨i,hi⟩ := nonempty
  funext z
  unfold rawMask shared
  rw [Finset.sum_eq_single (z i hi)]
  · apply indicator_eq
    constructor
    · intro same
      exact ⟨z i hi,fun j hj => congrFun (congrFun same j) hj⟩
    · rintro ⟨a,ha⟩
      exact funext fun j => funext fun hj => (ha j hj).trans (ha i hi).symm
  · intro a _ ne
    exact if_neg (fun zconst => ne (congrFun (congrFun zconst i) hi).symm)
  · simp

theorem rawDiagonal_wire (q : ℕ) : rawDiagonal (K := K) Bool (finAxis q) = wire q := by
  funext z
  unfold rawDiagonal wire
  rw [Finset.sum_eq_single (z false)]
  · apply indicator_eq
    constructor
    · intro same
      exact (congrFun same true).symm
    · intro equal
      funext b
      cases b with
      | false => rfl
      | true => exact equal.symm
  · intro a _ ne
    exact if_neg (fun h => ne (congrFun h false).symm)
  · simp

/-- The two numbered source legs are regrouped onto the actual Boolean
endpoints. Each such fiber contains exactly one leg. -/
def pairFiber (A : Axis) (b : Bool) :
    (fiberAxes (fun _ : Fin 2 => A) finTwoEquiv b).ix ≃ A.ix where
  toFun z := z (finTwoEquiv.symm b) (finTwoEquiv.apply_symm_apply b)
  invFun a _ _ := a
  left_inv z := by
    funext k hk
    have eq : finTwoEquiv.symm b = k :=
      finTwoEquiv.injective ((finTwoEquiv.apply_symm_apply b).trans hk.symm)
    subst k
    rfl
  right_inv _ := rfl

theorem numbered_pair (q : ℕ) :
    (fun z : SignalPrice.Labels (fun _ : Bool => finAxis q) =>
      group (fun _ : Fin 2 => finAxis q) finTwoEquiv (rawDiagonal (K := K) (Fin 2) (finAxis q))
        (fun b => (pairFiber (finAxis q) b).symm (z b))) = rawDiagonal Bool (finAxis q) := by
  funext z
  unfold group rawDiagonal
  apply Finset.sum_congr rfl
  intro a _
  apply indicator_eq
  change ((fun k : Fin 2 => z (finTwoEquiv k)) = fun _ => a) ↔ z = fun _ => a
  constructor
  · intro same
    funext b
    obtain ⟨k,rfl⟩ := finTwoEquiv.surjective b
    exact congrFun same k
  · rintro rfl
    rfl

/-- The source defines the occupied binary-diagonal value by enumerating
the actual physical point set and assigns value zero to its empty case. -/
def occupiedDiagonal {H : Type*}
    (price : {J : Type} → [Fintype J] → (J → H) → (A : Format J) → Coeff K A → ℝ)
    (S : Finset H) : ℝ :=
  if S.Nonempty then price (fun i : Fin S.card => (S.equivFin.symm i).val) _
    (rawDiagonal (Fin S.card) (finAxis 2)) else 0

def maskFiber [DecidableEq I] (A : Axis) (U : Finset I) (i : I) :
    (fiberAxes (fun _ : U => A) Subtype.val i).ix ≃ (ports A U i).ix where
  toFun f hi := f ⟨i,hi⟩ rfl
  invFun f j h := f (h ▸ j.property)
  left_inv f := by
    funext j h
    subst i
    rfl
  right_inv _ := rfl

theorem regroup_diagonal [DecidableEq I] (A : Axis) (U : Finset I) :
    (fun z : SignalPrice.Labels (ports A U) =>
      group (fun _ : U => A) Subtype.val (rawDiagonal (K := K) U A)
        (fun i => (maskFiber A U i).symm (z i))) = rawMask A U := by
  funext z
  unfold group rawDiagonal rawMask
  apply Finset.sum_congr rfl
  intro a _
  apply indicator_eq
  constructor
  · intro same
    funext i hi
    exact congrFun same ⟨i,hi⟩
  · intro same
    funext j
    exact congrFun (congrFun same j.val) j.property

def maskEquiv [DecidableEq I] (A B : Axis) (e : A.ix ≃ B.ix) (U : Finset I) (i : I) :
    (ports A U i).ix ≃ (ports B U i).ix where
  toFun z h := e (z h)
  invFun z h := e.symm (z h)
  left_inv z := funext fun h => e.symm_apply_apply (z h)
  right_inv z := funext fun h => e.apply_symm_apply (z h)

theorem shared_renumber [DecidableEq I] (A B : Axis) (e : A.ix ≃ B.ix) (U : Finset I) :
    (fun z : SignalPrice.Labels (ports B U) => shared (K := K) A U (fun i => (maskEquiv A B e U i).symm (z i))) =
      shared B U := by
  funext z
  unfold shared
  apply indicator_eq
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨e a,fun i hi => (e.apply_symm_apply _).symm.trans (congrArg e (ha i hi))⟩
  · rintro ⟨b,hb⟩
    exact ⟨e.symm b,fun i hi => congrArg e.symm (hb i hi)⟩

/-- The first matrix argument is a target basis index, as in the fixed
Crossing.IsRestriction definition. -/
def sourceRestricts [Fintype I] {A B : Format I} (T : Coeff K A) (U : Coeff K B) : Prop :=
  ∃ L : (i : I) → (A i).ix → (B i).ix → K, ∀ x : SignalPrice.Labels A,
    T x = ∑ y : SignalPrice.Labels B, U y * ∏ i, L i (x i) (y i)

theorem image_restricts [Fintype I] {A B : Format I} (f : ∀ i, (A i).ix → (B i).ix → K)
    (T : Coeff K A) : sourceRestricts (localImage f T) T :=
  ⟨fun i b a => f i a b,fun _ => rfl⟩

/-- General spectral algebra of the reference, in its finite coefficient
presentation. Pullback uses a surjective grouping map. The partial
diagonal exponent law uses the two literal finite diagonals. -/
structure SpectrumLemmas (K : Type*) [Field K] : Prop where
  grouping {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
      (σ : I → J) (onto : Function.Surjective σ) (φ : Point K J) :
    ∃ ψ : Point K I, ∀ (A : Format I) (T : Coeff K A), ψ.value A T = φ.value _ (group A σ T)
  maskDimension {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (φ : Point K I)
      (U : Finset I) (occupied : U.Nonempty) (q : ℕ) (positive : 0 < q) :
    Real.logb 2 (φ.value _ (rawMask (finAxis q) U)) =
      Real.logb 2 (φ.value _ (rawMask (finAxis 2) U)) * logDim q

/-- The published ambient Euclidean assignment, using distinct physical
points for the fixed spectral point. The separate spectral lemmas above
supply grouping of a point and the dimension law of a partial diagonal. -/
structure PublishedPlacement (K H : Type*) [Field K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  width : Width H
  price {I : Type} [Fintype I] (x : I → H) (A : Format I) (T : Coeff K A) : ℝ
  zero {I : Type} [Fintype I] (x : I → H) (A : Format I) (T : Coeff K A) (isZero : T = 0) :
    price x A T = 0
  collapsed {I : Type} [Fintype I] (a : H) (A : Format I) (T : Coeff K A) :
    price (fun _ => a) A T = 0
  regroup {I J : Type} [Fintype I] [Fintype J] (x : J → H) (σ : I → J)
    (A : Format I) (T : Coeff K A) : price (x ∘ σ) A T = price x _ (group A σ T)
  placedWire {I : Type} [Fintype I] (x : I → H) (q : ℕ) (u v : I) :
    price x _ (group (fun _ : Fin 2 => finAxis q) ![u,v] (rawDiagonal (K := K) (Fin 2) (finAxis q))) =
      dist (x u) (x v) * logDim q
  binaryDiagonal {I : Type} [Fintype I] [Nonempty I] (x : I → H) :
    price x _ (rawDiagonal (K := K) I (finAxis 2)) = occupiedDiagonal (K := K) (@price) (Finset.univ.image x)
  distinctBinaryWidth (S : Finset H) (nonempty : S.Nonempty) :
    price (fun i : Fin S.card => (S.equivFin.symm i).val) _ (rawDiagonal (K := K) (Fin S.card) (finAxis 2)) =
      width.value S
  diam_le {I : Type} [Fintype I] (x : I → H) (i j : I) :
    dist (x i) (x j) ≤ price x _ (rawDiagonal (K := K) I (finAxis 2))
  pointOnSet {J : Type} [Fintype J] [Nontrivial J] (x : J ↪ H) :
    ∃ φ : Point K J, ∀ {I : Type} [Fintype I] (σ : I → J) (A : Format I) (T : Coeff K A), T ≠ 0 →
      price (x ∘ σ) A T = width.value (Finset.univ.image x) * Real.logb 2 (φ.value _ (group A σ T))
  transport {I : Type} [Fintype I] (x y : I → H) (A : Format I) (T : Coeff K A) :
    dist (price x A T) (price y A T) ≤ ∑ i, dist (x i) (y i) * EuclideanCuts.logDim (Fintype.card (A i).ix)
  monotone {I : Type} [Fintype I] [Nonempty I] (x : I → H) {A B : Format I}
    (T : Coeff K A) (U : Coeff K B) (restriction : sourceRestricts T U) :
    price x A T ≤ price x B U
  independent {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (x : I → H)
    (A : J → Format I) (U : (j : J) → Coeff K (A j)) (nonzero : ∀ j, U j ≠ 0)
    (B : Format I) (T : Coeff K B)
    (sameClass : sourceRestricts T (finiteProduct A U) ∧ sourceRestricts (finiteProduct A U) T) :
    price x B T = ∑ j, price x (A j) (U j)
  congruent {I : Type} [Fintype I] (x y : I → H) (A : Format I)
    (T : Coeff K A) (nonzero : T ≠ 0) (same : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    price x A T = price y A T
  homogeneous {I : Type} [Fintype I] (x : I → H) (t : ℝ) (ht : 0 ≤ t)
    (A : Format I) (T : Coeff K A) (nonzero : T ≠ 0) :
    price (fun i => t • x i) A T = t * price x A T

#print axioms image_restricts
#print axioms numbered_pair
#print axioms rawMask_shared
#print axioms rawDiagonal_wire
#print axioms regroup_diagonal
#print axioms shared_renumber

end Paper7.CitedEuclidean
