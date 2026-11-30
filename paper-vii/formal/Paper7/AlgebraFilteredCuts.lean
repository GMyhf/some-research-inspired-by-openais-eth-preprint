import Paper7.AlgebraInnerRank

/-! G2. A cut branch contracts its actual cross-edge matrices with the
two arbitrary environments. Smith expansion and finite Fubini give
the filtered diagonal contribution, including empty and vanished cuts. -/

namespace Paper7.Filtered

open AlgebraCapacity SmallBall
open scoped BigOperators Matrix

structure CutBranch (R : Type*) (m n : ℕ) where
  edges : ℕ
  rows : Fin edges → ℕ
  cols : Fin edges → ℕ
  kernel : (e : Fin edges) → Matrix (Fin (rows e)) (Fin (cols e)) R
  left : Fin m → ((e : Fin edges) → Fin (rows e)) → R
  right : ((e : Fin edges) → Fin (cols e)) → Fin n → R

namespace CutBranch

variable {R : Type*} [CommRing R] {m n : ℕ}

def value (b : CutBranch R m n) : Matrix (Fin m) (Fin n) R :=
  fun i j => ∑ x, ∑ y, b.left i x*(∏e, b.kernel e (x e) (y e))*b.right y j

abbrev Labels {b : CutBranch R m n} (d : ∀e, RectSmith (b.kernel e)) := (e : Fin b.edges) → Fin (d e).k

/-- One exposed Smith-label tuple per actual cut edge, after summation of
all the remaining local indices separately on the two sides. -/
theorem diagonal_expand (b : CutBranch R m n) (d : ∀e, RectSmith (b.kernel e)) :
    ∃ (L : Fin m → Labels d → R) (U : Labels d → Fin n → R),
      ∀ i j, b.value i j=∑ z, L i z*(∏e, (d e).weight (z e))*U z j := by
  classical
  let A (x : (e : Fin b.edges) → Fin (b.rows e)) (z : Labels d) := ∏ e, (d e).outer (x e) (z e)
  let C (z : Labels d) (y : (e : Fin b.edges) → Fin (b.cols e)) := ∏ e, (d e).inner (z e) (y e)
  let w (z : Labels d) := ∏ e, (d e).weight (z e)
  have hk (e : Fin b.edges) i j : b.kernel e i j =
      ∑ z, (d e).outer i z*(d e).weight z*(d e).inner z j := by
    have h := congrFun (congrFun (d e).full_decomposition i) j
    rw [Matrix.mul_apply] at h
    simpa only [Matrix.mul_diagonal] using h
  have hxy (x y) : (∏e, b.kernel e (x e) (y e)) = ∑ z, A x z*w z*C z y := by
    simp_rw [hk]
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib,A,w,C]
  refine ⟨fun i z => ∑ x, b.left i x*A x z,fun z j => ∑ y, C z y*b.right y j,?_⟩
  intro i j
  let v x y z := b.left i x*(A x z*w z*C z y)*b.right y j
  calc
    _ = ∑ x, ∑ y, ∑ z, v x y z := by simp only [value,hxy,Finset.mul_sum,Finset.sum_mul,v]
    _ = ∑ x, ∑ z, ∑ y, v x y z := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ z, ∑ x, ∑ y, v x y z := Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum,v]
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      exact Finset.sum_congr rfl (fun x _ => by dsimp [w]; ring)

end CutBranch

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {π : O} {p m n : ℕ}

theorem product_visible {E : Type*} [Fintype E] (hπ : Irreducible π)
    (s : ℕ) (hs : s≤p) (w : E → DVRWord O p) (e : E → ℕ) (u : E → (DVRWord O p)ˣ)
    (he : ∀ i, w i=Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^e i)*u i) :
    truncate (O:=O) hs (∏i, w i)≠0 ↔ (∑i, e i)<s := by
  let f := truncate (O:=O) hs
  let mk := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^s)
  have hw : f (∏i,w i)=mk (π^(∑i,e i))*(∏i,f (u i)) := by
    simp only [map_prod,he,map_mul,Finset.prod_mul_distrib]
    congr 1
    change (∏ i, mk (π^e i))=mk (π^(∑i,e i))
    rw [← map_prod,Finset.prod_pow_eq_pow_sum]
  have hu : IsUnit (∏i,f (u i)) := by
    simpa using (∏ i,Units.map f.toMonoidHom (u i)).isUnit
  change f _≠0 ↔ _
  rw [hw]
  have hz (x : DVRWord O s) : x*(∏i,f (u i))=0 ↔ x=0 := by
    constructor
    · intro h; apply hu.mul_left_injective; simpa using h
    · rintro rfl; simp
  rw [ne_eq,hz]
  change ¬Ideal.Quotient.mk _ (π^(∑i,e i))=0 ↔ _
  rw [word_zero_iff hπ,← IsDiscreteValuationRing.addVal_le_iff_dvd,hπ.addVal_pow,hπ.addVal_pow]
  exact_mod_cast (not_le : ¬s≤∑i,e i ↔ (∑i,e i)<s)

/-- The full filtered cut inequality for a sum of independently separated
branches, with any concrete rectangular kernels, tested at every level. -/
theorem filtered_cut {g : ℕ} (hπ : Irreducible π) (s : ℕ) (hs0 : 0<s) (hs : s≤p)
    (M : Matrix (Fin m) (Fin n) (DVRWord O p)) (d : WordSmith π p M)
    (b : Fin g → CutBranch (DVRWord O p) m n)
    (K : ∀ u e, WordSmith π p ((b u).kernel e))
    (he : M=∑u, (b u).value) :
    d.visible s ≤ Nat.card {z : (u : Fin g) × ((e : Fin (b u).edges) → Fin (K u e).k) //
      (∑ e, (K z.1 e).exponent (z.2 e))<s} := by
  classical
  let f := truncate (O:=O) hs
  let Z := (u : Fin g) × ((e : Fin (b u).edges) → Fin (K u e).k)
  let w (z : Z) := ∏ e, (K z.1 e).weight (z.2 e)
  choose L U hLU using fun u => (b u).diagonal_expand (fun e => (K u e).toRectSmith)
  have hval i j : M.map f i j = ∑ z : Z, f (L z.1 i z.2)*f (w z)*f (U z.1 z.2 j) := by
    rw [he,Matrix.map_apply,Matrix.sum_apply,map_sum,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun u _ => by rw [hLU]; simp only [map_sum,map_mul,w]
  have hf := terms_factor (M.map f) (fun z : Z => f (w z))
    (fun i z => f (L z.1 i z.2)) (fun z j => f (U z.1 z.2 j)) hval
  have hr := (d.inner_rank hπ s hs0 hs).2 hf
  have hq (z : Z) : f (w z)≠0 ↔ (∑e,(K z.1 e).exponent (z.2 e))<s :=
    product_visible hπ s hs _ _ _ (fun e => (K z.1 e).coefficient (z.2 e))
  simpa only [hq] using hr

#print axioms CutBranch.diagonal_expand
#print axioms product_visible
#print axioms filtered_cut

end Paper7.Filtered
