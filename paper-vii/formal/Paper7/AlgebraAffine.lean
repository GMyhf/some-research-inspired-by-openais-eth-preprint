import Paper7.AlgebraSmallBall

/-! Sharp product domination for separately affine slot polynomials,
including all lower-degree terms and all additive offsets. -/

namespace Paper7.SmallBall

open scoped BigOperators

private theorem translate_kernel {G T : Type*} [AddCommGroup G] [AddCommGroup T] [Fintype G]
    (f : G →+ T) (c : T) :
    mass (fun z => f z+c=0) ≤ mass (fun z => f z=0) := by
  classical
  by_cases root : ∃ y, f y+c=0
  · obtain ⟨y,hy⟩ := root
    have h (x : G) : f (x+y)+c=0 ↔ f x=0 := by rw [map_add,add_assoc,hy,add_zero]
    apply le_of_eq
    change (∑ z, mark (f z+c=0)) = ∑ z, mark (f z=0)
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => mark (f x+c=0))]
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg mark (propext (h z))
  · push_neg at root
    simp [mass,mark,root]

theorem affine_slot_kernel {S R : Type*} [CommRing S] [CommRing R] [Fintype S] {m : ℕ}
    (φ : S →+* R) (a : Fin m → R) (C : R) (p : Fin m) (I : Ideal R) :
    mass (fun y : Fin m → S => (∑ i, φ (y i)*a i)+C ∈ I) ≤
      mass (fun y : Fin m → S => φ (y p)*a p ∈ I) := by
  let f : (Fin m → S) →+ R := {
    toFun y := ∑ i, φ (y i)*a i
    map_zero' := by simp
    map_add' x y := by simp [add_mul,Finset.sum_add_distrib] }
  let q := (Ideal.Quotient.mk I).toAddMonoidHom
  refine le_trans ?_ (one_slot_kernel φ a p I)
  have h := translate_kernel (q.comp f) (q C)
  change (mass fun y : Fin m → S => Ideal.Quotient.mk I (∑ i,φ (y i)*a i)+Ideal.Quotient.mk I C = 0)
    ≤ mass (fun y : Fin m → S => Ideal.Quotient.mk I (∑ i,φ (y i)*a i) = 0) at h
  simpa only [← map_add,Ideal.Quotient.eq_zero_iff_mem] using h

/-- Each node stores the coefficient of each variable in its slot and
a separate constant term; all are actual tables in the remaining slots. -/
def AffineTables (R : Type*) : List ℕ → Type _
  | [] => R
  | m::ms => (Fin m → AffineTables R ms) × AffineTables R ms

def affineEval {S R : Type*} [CommRing R] (φ : S → R) :
    (ms : List ℕ) → AffineTables R ms → Inputs S ms → R
  | [], c, _ => c
  | _::ms, (a,c), (y,x) => (∑ i, φ (y i)*affineEval φ ms (a i) x)+affineEval φ ms c x

def affineTop {R : Type*} : (ms : List ℕ) → AffineTables R ms → Indices ms → R
  | [], c, _ => c
  | _::ms, (a,_), (i,j) => affineTop ms (a i) j

/-- The original separate-affinity small-ball inequality, for arbitrary
ideals and potentially nonunit top coefficients. -/
theorem affine_product_extremizer {S R : Type*} [CommRing S] [CommRing R] [Fintype S]
    (φ : S →+* R) (ms : List ℕ) (c : AffineTables R ms) (p : Indices ms) (I : Ideal R) :
    mass (fun x => affineEval φ ms c x ∈ I) ≤
      mass (fun x => pivotProduct φ ms p x * affineTop ms c p ∈ I) := by
  classical
  induction ms generalizing I with
  | nil =>
    cases p
    simp only [affineEval,affineTop,pivotProduct,one_mul]
    exact le_rfl
  | cons m ms ih =>
    rcases p with ⟨i,j⟩
    rcases c with ⟨c,k⟩
    let a (x : Inputs S ms) (u : Fin m) := affineEval φ ms (c u) x
    let b (x : Inputs S ms) := affineEval φ ms k x
    let w := affineTop ms (c i) j
    change (∑ v : (Fin m → S) × Inputs S ms, mark ((∑ u,φ (v.1 u)*a v.2 u)+b v.2 ∈ I)) ≤
      ∑ v : (Fin m → S) × Inputs S ms, mark (φ (v.1 i)*pivotProduct φ ms j v.2*w ∈ I)
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ x : Inputs S ms, ∑ y : Fin m → S, mark ((∑ k,φ (y k)*a x k)+b x ∈ I) :=
        Finset.sum_comm
      _ ≤ ∑ x : Inputs S ms, ∑ y : Fin m → S, mark (φ (y i)*a x i ∈ I) :=
        Finset.sum_le_sum (fun x _ => affine_slot_kernel φ (a x) (b x) i I)
      _ = ∑ y : Fin m → S, ∑ x : Inputs S ms, mark (φ (y i)*a x i ∈ I) := Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        let J : Ideal R := Submodule.comap (LinearMap.mulLeft R (φ (y i))) I
        have hh := ih (c i) j J
        change (∑ x, mark (φ (y i)*a x i ∈ I)) ≤ ∑ x, mark (φ (y i)*(pivotProduct φ ms j x*w) ∈ I) at hh
        simpa only [mul_assoc] using hh

#print axioms affine_slot_kernel
#print axioms affine_product_extremizer

end Paper7.SmallBall
