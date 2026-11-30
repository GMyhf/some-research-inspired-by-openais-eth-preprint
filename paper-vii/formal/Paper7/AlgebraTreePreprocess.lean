import Paper7.AlgebraTreeFormColumns

/-! Bottom-up preprocessing retains the actual local ranks on the given tensor
shape. The stored field elements in the new tables have integral coordinates. -/

namespace Paper7.TreeDescent.Elimination

open scoped BigOperators
open Computation

inductive Ranked (R : Type u) : Shape → ℕ → Type u where
  | leaf {a w r : ℕ} (table : Fin a → Fin r → R) : Ranked R (.leaf a w) r
  | join {w ra rb r : ℕ} {l b : Shape} (left : Ranked R l ra) (right : Ranked R b rb)
      (table : (Fin ra × Fin rb) → Fin r → R) : Ranked R (.join w l b) r

def Ranked.state {R : Type*} [CommRing R] {t : Shape} {r : ℕ} :
    Ranked R t r → t.Index → Fin r → R
  | .leaf c, x => c x
  | .join l b M, x => tensorValue M (l.state x.1) (b.state x.2)

def Ranked.applyMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {t : Shape} {r : ℕ} :
    Ranked R t r → Ranked S t r
  | .leaf c => .leaf (fun i j => φ (c i j))
  | .join l b M => .join (l.applyMap φ) (b.applyMap φ) (fun i j => φ (M i j))

theorem Ranked.state_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {t : Shape} {r : ℕ}
    (T : Ranked R t r) (x : t.Index) (j : Fin r) : (T.applyMap φ).state x j = φ (T.state x j) := by
  induction T with
  | leaf => rfl
  | join l b M hl hb =>
    simp [Ranked.applyMap,Ranked.state,tensorValue,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,hl,hb]

structure Prepared (K : Type*) (t : Shape) where
  rank : ℕ
  gen : Fin rank → Fin t.width → K
  coeffs : Ranked K t rank

variable (O K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

noncomputable def preprocess : (t : Shape) → t.Tables K → Computation (Prepared K t)
  | .leaf a w, d => (eliminate O K w a d).map fun g => ⟨g.rank,g.vector,.leaf g.coeff⟩
  | .join w l r, d => (preprocess l d.1).bind fun L => (preprocess r d.2.1).bind fun R =>
      (columns d.2.2 L.gen R.gen).bind fun A => (eliminate O K w (L.rank*R.rank) A).map fun g =>
        ⟨g.rank,g.vector,.join L.coeffs R.coeffs (fun i => g.coeff (finProdFinEquiv i))⟩

theorem preprocess_leaf_cost (a w : ℕ) (d : (Shape.leaf a w).Tables K) :
    (preprocess O K (.leaf a w) d).steps ≤ (w+a)^3 := elimination_cubic O K w a d

/-- The actual ranks of these two particular child tables determine the new column count. -/
theorem preprocess_join_cost (w : ℕ) (l r : Shape) (d : (Shape.join w l r).Tables K) :
    let L := preprocess O K l d.1
    let R := preprocess O K r d.2.1
    (preprocess O K (.join w l r) d).steps ≤ L.steps + R.steps +
      3*w*l.width*r.width*L.value.rank*R.value.rank + (w+L.value.rank*R.value.rank)^3 := by
  let L := preprocess O K l d.1
  let R := preprocess O K r d.2.1
  let A := columns d.2.2 L.value.gen R.value.gen
  have h := elimination_cubic O K w (L.value.rank*R.value.rank) A.value
  change L.steps + (R.steps + (A.steps + (eliminate O K w _ A.value).steps)) ≤ _
  have hA : A.steps = 3*w*l.width*r.width*L.value.rank*R.value.rank := columns_steps _ _ _
  change _ ≤ L.steps + R.steps + 3*w*l.width*r.width*L.value.rank*R.value.rank +
    (w+L.value.rank*R.value.rank)^3
  rw [hA]
  omega

end Paper7.TreeDescent.Elimination

#print axioms Paper7.TreeDescent.Elimination.Ranked.state_map
#print axioms Paper7.TreeDescent.Elimination.preprocess_join_cost
