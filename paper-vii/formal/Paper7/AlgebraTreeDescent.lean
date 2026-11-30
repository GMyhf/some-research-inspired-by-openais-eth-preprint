import Paper7.AlgebraTreeLattice
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.BilinearMap

/-! v11 A2, a fixed-shape tensor tree over a fraction field. Compilation
uses leaf columns and local pairs of fractional-state generators only.
Reduced tables keep the original width at every node by padding. -/

namespace Paper7.TreeDescent

open scoped BigOperators

inductive Shape where
  | leaf (alphabet width : ℕ)
  | join (width : ℕ) (left right : Shape)

def Shape.width : Shape → ℕ
  | .leaf _ w | .join w _ _ => w

/-- One complete coefficient lookup chooses one index at every leaf.
The product at a join makes all pairs of child choices legal. -/
def Shape.Index : Shape → Type
  | .leaf a _ => Fin a
  | .join _ l r => l.Index × r.Index

/-- Old and descended trees use the identical family of finite arrays. -/
def Shape.Tables (R : Type*) : Shape → Type _
  | .leaf a w => Fin a → Fin w → R
  | .join w l r => l.Tables R × r.Tables R × ((Fin l.width × Fin r.width) → Fin w → R)

def tensorValue {R : Type*} [CommRing R] {a b w : ℕ} (m : (Fin a × Fin b) → Fin w → R)
    (x : Fin a → R) (y : Fin b → R) : Fin w → R := ∑ i, ∑ j, (x i*y j) • m (i,j)

noncomputable def tensorMap {R : Type*} [CommRing R] {a b w : ℕ} (m : (Fin a × Fin b) → Fin w → R) :
    (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin w → R) := by
  apply LinearMap.mk₂ R (tensorValue m)
  · intro x y z; simp [tensorValue,add_mul,add_smul,Finset.sum_add_distrib]
  · intro k x y; simp [tensorValue,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_smul]
  · intro x y z; simp [tensorValue,mul_add,add_smul,Finset.sum_add_distrib]
  · intro k x y; simp [tensorValue,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_left_comm,mul_smul]

def state {R : Type*} [CommRing R] (t : Shape) : t.Tables R → t.Index → Fin t.width → R :=
  match t with
  | .leaf _ _ => fun d i => d i
  | .join _ l r => fun d i => tensorValue d.2.2 (state l d.1 i.1) (state r d.2.1 i.2)

def mapTables {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : Shape) :
    t.Tables R → t.Tables S :=
  match t with
  | .leaf _ _ => fun d i j => φ (d i j)
  | .join _ l r => fun d => ⟨mapTables φ l d.1, mapTables φ r d.2.1, fun k j => φ (d.2.2 k j)⟩

theorem mapTables_state {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : Shape) (d : t.Tables R) (x : t.Index) (j : Fin t.width) :
    state t (mapTables φ t d) x j = φ (state t d x j) := by
  induction t with
  | leaf => rfl
  | join w l r hl hr =>
    simp [state,mapTables,tensorValue,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,hl,hr]

private theorem bilinear_reachable {R : Type*} [CommRing R] {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module R U] [Module R V] [Module R W]
    {I J : Type*} (μ : U →ₗ[R] V →ₗ[R] W) (a : I → U) (b : J → V)
    {u : U} {v : V} (hu : u ∈ Submodule.span R (Set.range a)) (hv : v ∈ Submodule.span R (Set.range b)) :
    μ u v ∈ Submodule.span R (Set.range (fun i : I × J => μ (a i.1) (b i.2))) := by
  let M := Submodule.span R (Set.range (fun i : I × J => μ (a i.1) (b i.2)))
  change μ u v ∈ M
  apply Submodule.span_induction₂ (p := fun x y _ _ => μ x y ∈ M) _ _ _ _ _ _ _ hu hv
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact Submodule.subset_span (Set.mem_range_self (i,j))
  · intro y _; simpa only [μ.map_zero₂] using M.zero_mem
  · intro x _; simp
  · intro x y z _ _ _ hx hy; rw [μ.map_add₂]; exact M.add_mem hx hy
  · intro x y z _ _ _ hy hz; rw [map_add]; exact M.add_mem hy hz
  · intro k x y _ _ hxy; rw [μ.map_smul₂]; exact M.smul_mem _ hxy
  · intro k x y _ _ hxy; rw [map_smul]; exact M.smul_mem _ hxy

private theorem bilinear_synthesis {R : Type*} [CommRing R] {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module R U] [Module R V] [Module R W]
    {a b w : ℕ} (μ : U →ₗ[R] V →ₗ[R] W) (l : Fin a → U) (r : Fin b → V) (g : Fin w → W)
    (m : (Fin a × Fin b) → Fin w → R)
    (hs : ∀ i j, μ (l i) (r j) = Fintype.linearCombination R g (m (i,j)))
    (x : Fin a → R) (y : Fin b → R) :
    μ (Fintype.linearCombination R l x) (Fintype.linearCombination R r y) =
      Fintype.linearCombination R g (tensorValue m x y) := by
  calc
    _ = ∑ i, ∑ j, (x i*y j) • μ (l i) (r j) := by
      change μ (∑ i, x i • l i) (∑ j, y j • r j) = _
      rw [μ.map_sum₂]
      simp only [map_sum, map_smul, LinearMap.smul_apply, ← mul_smul, mul_comm]
    _ = ∑ i, ∑ j, (x i*y j) • Fintype.linearCombination R g (m (i,j)) := by
      simp only [hs]
    _ = _ := by simp only [tensorValue,map_sum,map_smul]

variable (O K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

/-- Internal bases are allowed to have arbitrary poles. Their integral
coefficient tables are produced bottom-up on the original finite shape. -/
theorem integral_tree_coordinates (t : Shape) (d : t.Tables K) :
    ∃ (C : t.Tables O) (g : Fin t.width → Fin t.width → K),
      (∀ j, g j ∈ Submodule.span O (Set.range (state t d))) ∧
      ∀ x, state t d x = Fintype.linearCombination O g (state t C x) := by
  induction t with
  | leaf a w =>
    obtain ⟨g,c,hg,hc⟩ := fractional_column_generators O K w d
    exact ⟨c,g,hg,hc⟩
  | join w l r ihl ihr =>
    obtain ⟨A,ga,hga,hA⟩ := ihl d.1
    obtain ⟨B,gb,hgb,hB⟩ := ihr d.2.1
    let μ := (tensorMap d.2.2).restrictScalars₁₂ O O
    let v (t : Fin l.width × Fin r.width) := μ (ga t.1) (gb t.2)
    obtain ⟨g,c,hg,hc⟩ := fractional_column_generators O K w v
    let P := Submodule.span O (Set.range (state (.join w l r) d))
    have hinc : Submodule.span O (Set.range v) ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact bilinear_reachable μ (state l d.1) (state r d.2.1) (hga i.1) (hgb i.2)
    refine ⟨⟨A,B,c⟩,g,fun j => hinc (hg j),?_⟩
    rintro ⟨x,y⟩
    change μ (state l d.1 x) (state r d.2.1 y) = _
    rw [hA,hB]
    exact bilinear_synthesis μ ga gb g c (fun i j => hc (i,j)) _ _

/-- The output coefficients are integral in the fraction field, and only
these output coefficients are assumed integral. Every scalar quotient,
in particular the residue field or O/(π^s), receives same-shape tables
with the original widths plus an integral linear root evaluation. -/
theorem fraction_tree_descent (t : Shape) (d : t.Tables K) (root : Fin t.width)
    (P : t.Index → O) (hint : ∀ x, state t d x root = algebraMap O K (P x)) :
    ∃ (C : t.Tables O) (a : Fin t.width → O),
      (∀ x, ∑ j, state t C x j * a j = P x) ∧
      ∀ (S : Type*) [CommRing S] (φ : O →+* S) (x : t.Index),
        ∑ j, state t (mapTables φ t C) x j * φ (a j) = φ (P x) := by
  obtain ⟨C,g,hg,hc⟩ := integral_tree_coordinates O K t d
  let ev : (Fin t.width → K) →ₗ[O] K := LinearMap.proj root
  let I := LinearMap.range (Algebra.linearMap O K)
  have hm : Submodule.span O (Set.range (state t d)) ≤ I.comap ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨P x,(hint x).symm⟩
  choose a ha using fun j => (show ∃ u : O, algebraMap O K u = g j root from hm (hg j))
  have hP (x : t.Index) : ∑ j, state t C x j*a j = P x := by
    apply IsFractionRing.injective O K
    rw [map_sum, ← hint, hc, Fintype.linearCombination_apply]
    simp [Finset.sum_apply,Pi.smul_apply,Algebra.smul_def,ha]
  exact ⟨C,a,hP,fun S _ φ x => by simp [mapTables_state, ← map_mul, ← map_sum, hP]⟩

#print axioms mapTables_state
#print axioms integral_tree_coordinates
#print axioms fraction_tree_descent

end Paper7.TreeDescent
