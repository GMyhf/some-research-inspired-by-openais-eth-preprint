import Paper7.AlgebraSmith
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Rectangular Smith coordinates for arbitrary matrices over any
commutative ring with total divisibility. The coordinate maps are
invertible on their actual row and column spaces separately. -/

namespace Paper7.AlgebraCapacity

open scoped BigOperators

variable {R : Type*} [CommRing R]

def rectPair {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) (x : Fin m → R) (y : Fin n → R) : R :=
  ∑ i, ∑j, B i j*x i*y j

structure RectSmith {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) where
  k : ℕ
  row : Fin k ↪ Fin m
  col : Fin k ↪ Fin n
  left : (Fin m → R) ≃ₗ[R] (Fin m → R)
  right : (Fin n → R) ≃ₗ[R] (Fin n → R)
  weight : Fin k → R
  ordered : ∀ i j, i≤j → weight i ∣ weight j
  preserves : ∀ a, (∀ i j, a ∣ B i j) → ∀ z, a ∣ weight z
  pairing : ∀ x y, rectPair B x y=∑ z, weight z*left x (row z)*right y (col z)

private def prependEmbedding {m n : ℕ} (f : Fin m ↪ Fin n) : Fin (m+1) ↪ Fin (n+1) where
  toFun := Fin.cons 0 (fun i => (f i).succ)
  inj' := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all
    exact ((Fin.succ_ne_zero _) h.symm).elim

theorem rect_pivot_identity {m n : ℕ} (B : Matrix (Fin (m+1)) (Fin (n+1)) R)
    (c : Fin m → R) (r : Fin n → R) (hc : ∀ i, B i.succ 0 = B 0 0 * c i)
    (hr : ∀ j, B 0 j.succ = B 0 0 * r j) (x : Fin (m+1) → R) (y : Fin (n+1) → R) :
    rectPair B x y = B 0 0 * (x 0 + ∑ i, c i*x i.succ) * (y 0 + ∑ j, r j*y j.succ) +
      rectPair (fun i j => B i.succ j.succ - B 0 0*c i*r j)
        (fun i => x i.succ) (fun j => y j.succ) := by
  let a := B 0 0
  have hrow : (∑ j : Fin n, B 0 j.succ*x 0*y j.succ) = a*x 0*(∑ j, r j*y j.succ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hr]; dsimp [a]; ring
  have hcol : (∑ i : Fin m, B i.succ 0*x i.succ*y 0) = a*(∑ i, c i*x i.succ)*y 0 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]; dsimp [a]; ring
  have hcross : (∑ i, ∑ j, a*c i*r j*x i.succ*y j.succ) =
      a*(∑ i, c i*x i.succ)*(∑ j, r j*y j.succ) := by
    rw [Finset.mul_sum Finset.univ (fun i => c i*x i.succ) a, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [rectPair, Fin.sum_univ_succ, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hrow,hcol,hcross]
  dsimp [a]
  ring

theorem rectangular_smith_exists (total : ∀ x y : R, x ∣ y ∨ y ∣ x) (m n : ℕ)
    (B : Matrix (Fin m) (Fin n) R) : Nonempty (RectSmith B) := by
  classical
  induction m generalizing n with
  | zero =>
    exact ⟨⟨0,Function.Embedding.refl _,⟨Fin.elim0,fun i => i.elim0⟩,
      LinearEquiv.refl _ _,LinearEquiv.refl _ _,Fin.elim0,
      fun i => i.elim0,fun _ _ i => i.elim0,by simp [rectPair]⟩⟩
  | succ m ih =>
    cases n with
    | zero =>
      exact ⟨⟨0,⟨Fin.elim0,fun i => i.elim0⟩,Function.Embedding.refl _,
        LinearEquiv.refl _ _,LinearEquiv.refl _ _,Fin.elim0,
        fun i => i.elim0,fun _ _ i => i.elim0,by simp [rectPair]⟩⟩
    | succ n =>
      obtain ⟨ij,hm⟩ := exists_dvd_pivot total (fun t : Fin (m+1) × Fin (n+1) => B t.1 t.2)
      let er := Equiv.swap 0 ij.1
      let ec := Equiv.swap 0 ij.2
      let M : Matrix (Fin (m+1)) (Fin (n+1)) R := fun i j => B (er i) (ec j)
      have hd (i j) : M 0 0 ∣ M i j := by simpa [M,er,ec] using hm (er i,ec j)
      choose c hc using fun i : Fin m => hd i.succ 0
      choose r hr using fun j : Fin n => hd 0 j.succ
      let S : Matrix (Fin m) (Fin n) R := fun i j => M i.succ j.succ-M 0 0*c i*r j
      obtain ⟨t⟩ := ih n S
      let v : Fin (t.k+1) → R := Fin.cons (M 0 0) t.weight
      have hdS (a : R) (ha : ∀ i j, a ∣ M i j) (i : Fin m) (j : Fin n) : a ∣ S i j :=
        dvd_sub (ha _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ha 0 0) _) _)
      refine ⟨⟨t.k+1,prependEmbedding t.row,prependEmbedding t.col,
        (reorder er).trans (pivotChange c t.left),(reorder ec).trans (pivotChange r t.right),
        v,?_,?_,?_⟩⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j => exact t.preserves _ (hdS _ hd) j
        | succ i =>
          cases j using Fin.cases with
          | zero => exact (Nat.not_succ_le_zero i.val hij).elim
          | succ j => exact t.ordered i j (Fin.succ_le_succ_iff.mp hij)
      · intro a ha i
        have haM (i j) : a ∣ M i j := ha _ _
        cases i using Fin.cases with
        | zero => exact haM 0 0
        | succ i => exact t.preserves a (hdS a haM) i
      · intro x y
        let x' := reorder er x
        let y' := reorder ec y
        have hperm : rectPair M x' y' = rectPair B x y := by
          unfold rectPair
          calc
            _ = ∑ i, ∑ j, B (er i) j*x (er i)*y j :=
              Finset.sum_congr rfl fun i _ => Equiv.sum_comp ec (fun j => B (er i) j*x (er i)*y j)
            _ = _ := Equiv.sum_comp er (fun i => ∑ j, B i j*x i*y j)
        rw [← hperm,rect_pivot_identity M c r hc hr,Fin.sum_univ_succ]
        change _ +rectPair S (fun i => x' i.succ) (fun j => y' j.succ) = _
        rw [t.pairing]
        rfl

theorem rect_entries {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} (t : RectSmith B) (i : Fin m) (j : Fin n) :
    B i j = ∑ z, t.weight z*t.left (Pi.single i 1) (t.row z)*t.right (Pi.single j 1) (t.col z) := by
  have h := t.pairing (Pi.single i 1) (Pi.single j 1)
  simpa [rectPair,Pi.single_apply,mul_ite] using h

#print axioms rectangular_smith_exists
#print axioms rect_entries

end Paper7.AlgebraCapacity
