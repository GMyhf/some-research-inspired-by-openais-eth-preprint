import Paper7.MainMarkedMagnitude

/-! Integer numerator estimates for the two-axis truncated sparse factors.
The sum of absolute coefficients is submultiplicative after discarding any
out-of-range term. This applies at every intermediate product. -/
namespace Paper7.MainMarkedMagnitude
open MainMarkedReuse MainScan MainGroups MainMeasurements
open scoped BigOperators Classical

abbrev Index (v j : ℕ) := Fin v×Fin j

def destination {v j : ℕ} (a b : Index v j) : Option (Index v j) :=
  if h : a.1.val+b.1.val<v ∧ a.2.val+b.2.val<j then
    some (⟨_,h.1⟩,⟨_,h.2⟩) else none

def product {v j : ℕ} (a b : Index v j→ℤ) (k : Index v j) :=
  ∑ t : Index v j×Index v j,if destination t.1 t.2=some k then a t.1*b t.2 else 0

theorem single {X : Type} [Fintype X] [DecidableEq X] (o : Option X) (w : ℕ) :
    (∑ k : X,if o=some k then w else 0)≤w := by
  cases o with
  | none => simp
  | some k => simp

theorem product_mass {v j : ℕ} (a b : Index v j→ℤ) : mass (product a b)≤mass a*mass b := by
  let f (t : Index v j×Index v j) (k : Index v j) := if destination t.1 t.2=some k then a t.1*b t.2 else 0
  calc
    _ ≤ ∑ k : Index v j,∑ t : Index v j×Index v j,(f t k).natAbs :=
      Finset.sum_le_sum (fun k _ => abs_sum Finset.univ (fun t => f t k))
    _ = ∑ t : Index v j×Index v j,∑ k : Index v j,if destination t.1 t.2=some k then (a t.1*b t.2).natAbs else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro k _
      dsimp [f]; split <;> rfl
    _ ≤ ∑ t : Index v j×Index v j,(a t.1*b t.2).natAbs := Finset.sum_le_sum (fun t _ => single ..)
    _ = _ := by
      rw [Fintype.sum_prod_type,mass,mass,Finset.sum_mul]
      simp only [Int.natAbs_mul,Finset.mul_sum]

variable {V F : Type} [DecidableEq V]

theorem group_numerator (L : Layout V F) (M : Finset V) (g : Fin L.ng) (weight : V→Bool→ℤ)
    (bits : V→ℕ) (limit : ∀i∈M,∀b,(weight i b).natAbs≤2^(bits i)) {v j : ℕ}
    (selected_ : Finset (Finset (Fin (L.size g)))) (coeff : Finset (Fin (L.size g))→Index v j→ℤ)
    (old : ℕ) (bound : ∀u∈selected_,mass (coeff u)≤old) :
    mass (fun k => ∑u∈selected_,(∏ i : ↥(owned L M g),weight (L.coords ⟨g,i.1⟩) (decide (i.1∈u)))*coeff u k) ≤
      2^(∑i : ↥(owned L M g),bits (L.coords ⟨g,i.1⟩))*(2^(L.size g)*old) := by
  apply (combination selected_ coeff _ (fun _ => old) _ bound ?_).trans
  · apply Nat.mul_le_mul_left
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ selected_).trans_eq (by simp))
  · intro u _
    let B (i : ↥(owned L M g)) := bits (L.coords ⟨g,i.1⟩)
    let W (i : ↥(owned L M g)) (b : Bool) := weight (L.coords ⟨g,i.1⟩) b
    exact mark_bound Finset.univ W B (fun i => decide (i.val∈u))
      (fun i _ => limit _ (Finset.mem_filter.mp i.property).2)

def products {v j : ℕ} (a : List (Index v j→ℤ)) (base : Index v j→ℤ) : Index v j→ℤ :=
  a.foldl product base

theorem partial_products {v j : ℕ} (a : List (Index v j→ℤ)) (base : Index v j→ℤ) :
    mass (products a base)≤mass base * (a.map mass).prod := by
  induction a generalizing base with
  | nil => simp [products]
  | cons f fs ih =>
    apply (ih (product base f)).trans
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (fs.map mass).prod (product_mass base f)

theorem group_growth {N : Type} [Fintype N] (b : N→ℕ) (cap : N→ℕ) (actual : N→ℕ)
    (h : ∀g,actual g≤2^(b g)*cap g) :
    (∏g,actual g)≤2^(∑g,b g)*(∏g,cap g) := by
  apply (Finset.prod_le_prod' (fun g _ => h g)).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem allocation (L : Layout V F) (M : Finset V) (B : V→ℕ) (s : Finset (Fin L.ng)) :
    (∑ g∈s,∑i : ↥(owned L M g),B (L.coords ⟨g,i.1⟩))≤ ∑i∈M,B i := by
  classical
  calc
    _ ≤ ∑ g,∑i : ↥(owned L M g),B (L.coords ⟨g,i.1⟩) := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ = ∑ w : (Σg,Fin (L.size g)),if L.coords w∈M then B (L.coords w) else 0 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_coe_sort (owned L M g) (fun i => B (L.coords ⟨g,i⟩))]
      simp [owned,Finset.sum_filter]
    _ = _ := by
      let u (i : V) := if i∈M then B i else 0
      haveI : Fintype V := Fintype.ofEquiv _ L.coords
      exact (L.coords.sum_comp u).trans (by simp [u])

end Paper7.MainMarkedMagnitude
#print axioms Paper7.MainMarkedMagnitude.group_numerator
#print axioms Paper7.MainMarkedMagnitude.allocation
#print axioms Paper7.MainMarkedMagnitude.partial_products
