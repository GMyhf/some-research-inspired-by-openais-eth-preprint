import Paper7.AlgebraReadout

/-! Smith pairing coordinates over a coefficient chain ring with zero
divisors. The induction selects a pivot dividing every entry, swaps it to
the origin, and clears both of its directions without dividing in the ring. -/

namespace Paper7.AlgebraCapacity

open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem word_divisibility_total {K : Type*} [Field K] {p : ℕ} (w : CoefficientWord R K p)
    (a b : R) : a ∣ b ∨ b ∣ a := by
  have hval (x : R) : (∃ j, ∃ u : Rˣ, x = (2 : R)^j * u) ∨ x = 0 := by
    rcases power_unit_or_dvd 2 w.red w.onto w.kernel p w.truncates p x with
      ⟨j,_,u,hj⟩ | hz
    · exact Or.inl ⟨j,u,hj⟩
    · exact Or.inr (by simpa [w.truncates] using hz)
  rcases hval a with ⟨i,u,rfl⟩ | rfl
  · rcases hval b with ⟨j,v,rfl⟩ | rfl
    · have hdiv (i j : ℕ) (u v : Rˣ) (h : i ≤ j) :
          (2 : R)^i * u ∣ 2^j * v := by
        obtain ⟨t,ht⟩ := pow_dvd_pow (2 : R) h
        refine ⟨(↑u⁻¹ : R)*(t*↑v), ?_⟩
        simp [ht, mul_assoc]
      exact (le_total i j).elim (fun h => Or.inl (hdiv i j u v h)) (fun h => Or.inr (hdiv j i v u h))
    · exact Or.inl (dvd_zero _)
  · exact Or.inr (dvd_zero _)

theorem exists_dvd_pivot {ι : Type*} [Fintype ι] [Nonempty ι]
    (total : ∀ x y : R, x ∣ y ∨ y ∣ x) (f : ι → R) :
    ∃ i, ∀ j, f i ∣ f j := by
  classical
  have h (s : Finset ι) (hs : s.Nonempty) : ∃ i ∈ s, ∀ j ∈ s, f i ∣ f j := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton x => exact ⟨x, by simp, by simp⟩
    | cons a s ha hs ih =>
      obtain ⟨i,hi,hm⟩ := ih
      rcases total (f a) (f i) with hai | hia
      · refine ⟨a, by simp, fun j hj => ?_⟩
        rcases Finset.mem_cons.mp hj with rfl | hj
        · rfl
        · exact hai.trans (hm j hj)
      · refine ⟨i, by simp [hi], fun j hj => ?_⟩
        rcases Finset.mem_cons.mp hj with rfl | hj
        · exact hia
        · exact hm j hj
  obtain ⟨i,_,hi⟩ := h Finset.univ Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

def pairingValue {n : ℕ} (B : Fin n → Fin n → R) (x y : Fin n → R) : R :=
  ∑ i, ∑ j, B i j * x i * y j

structure SmithPairing {n : ℕ} (B : Fin n → Fin n → R) where
  left : (Fin n → R) ≃ₗ[R] (Fin n → R)
  right : (Fin n → R) ≃ₗ[R] (Fin n → R)
  weight : Fin n → R
  ordered : ∀ i j, i ≤ j → weight i ∣ weight j
  preservesDivisors : ∀ a, (∀ i j, a ∣ B i j) → ∀ i, a ∣ weight i
  pairing : ∀ x y, pairingValue B x y = ∑ i, weight i * left x i * right y i

def reorder {n : ℕ} (e : Fin n ≃ Fin n) : (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toFun x i := x (e i)
  invFun x i := x (e.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def pivotChange {n : ℕ} (c : Fin n → R) (T : (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    (Fin (n+1) → R) ≃ₗ[R] (Fin (n+1) → R) where
  toFun x := Fin.cons (x 0 + ∑ i, c i * x i.succ) (T (fun i => x i.succ))
  invFun y := let z := T.symm (fun i => y i.succ)
              Fin.cons (y 0 - ∑ i, c i * z i) z
  left_inv x := by funext i; cases i using Fin.cases <;> simp
  right_inv y := by funext i; cases i using Fin.cases <;> simp
  map_add' x y := by
    funext i
    cases i using Fin.cases with
    | zero => simp [mul_add, Finset.sum_add_distrib]; abel
    | succ i =>
      change T ((fun j => x j.succ) + fun j => y j.succ) i = _
      rw [map_add]
      rfl
  map_smul' r x := by
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, RingHom.id_apply, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    | succ i =>
      change T (r • (fun j => x j.succ)) i = _
      rw [map_smul]
      rfl

private theorem pivot_identity {n : ℕ} (B : Fin (n+1) → Fin (n+1) → R)
    (c r : Fin n → R) (hc : ∀ i, B i.succ 0 = B 0 0 * c i)
    (hr : ∀ j, B 0 j.succ = B 0 0 * r j) (x y : Fin (n+1) → R) :
    pairingValue B x y = B 0 0 * (x 0 + ∑ i, c i*x i.succ) * (y 0 + ∑ j, r j*y j.succ) +
      pairingValue (fun i j => B i.succ j.succ - B 0 0*c i*r j)
        (fun i => x i.succ) (fun j => y j.succ) := by
  let a := B 0 0
  have hrow : (∑ j : Fin n, B 0 j.succ*x 0*y j.succ) = a*x 0*(∑ j, r j*y j.succ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hr]; dsimp [a]; ring
  have hcol : (∑ i : Fin n, B i.succ 0*x i.succ*y 0) = a*(∑ i, c i*x i.succ)*y 0 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]; dsimp [a]; ring
  have hcross : (∑ i, ∑ j, a*c i*r j*x i.succ*y j.succ) =
      a*(∑ i, c i*x i.succ)*(∑ j, r j*y j.succ) := by
    rw [Finset.mul_sum Finset.univ (fun i => c i*x i.succ) a, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [pairingValue, Fin.sum_univ_succ, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hrow,hcol,hcross]
  dsimp [a]
  ring

/-- Existence of Smith form with an ordered divisibility chain over rings in
which divisibility is total. The statement includes zeros and singular forms. -/
theorem smith_pairing_exists (total : ∀ x y : R, x ∣ y ∨ y ∣ x) (n : ℕ)
    (B : Fin n → Fin n → R) : Nonempty (SmithPairing B) := by
  classical
  induction n with
  | zero =>
    exact ⟨⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, Fin.elim0,
      fun i => i.elim0, fun _ _ i => i.elim0, by simp [pairingValue]⟩⟩
  | succ n ih =>
    obtain ⟨ij,hm⟩ := exists_dvd_pivot total (fun t : Fin (n+1) × Fin (n+1) => B t.1 t.2)
    let er := Equiv.swap 0 ij.1
    let ec := Equiv.swap 0 ij.2
    let M (i j : Fin (n+1)) := B (er i) (ec j)
    have hd (i j : Fin (n+1)) : M 0 0 ∣ M i j := by
      simpa [M,er,ec] using hm (er i,ec j)
    choose c hc using fun i : Fin n => hd i.succ 0
    choose r hr using fun j : Fin n => hd 0 j.succ
    let S (i j : Fin n) := M i.succ j.succ - M 0 0*c i*r j
    obtain ⟨t⟩ := ih S
    let v : Fin (n+1) → R := Fin.cons (M 0 0) t.weight
    have hdS (a : R) (ha : ∀ i j, a ∣ M i j) (i j : Fin n) : a ∣ S i j :=
      dvd_sub (ha _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ha 0 0) _) _)
    refine ⟨⟨(reorder er).trans (pivotChange c t.left), (reorder ec).trans (pivotChange r t.right), v,
      ?_, ?_, ?_⟩⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact t.preservesDivisors _ (hdS _ hd) j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_succ_le_zero i.val hij).elim
        | succ j => exact t.ordered i j (Fin.succ_le_succ_iff.mp hij)
    · intro a ha i
      have haM (i j) : a ∣ M i j := ha _ _
      cases i using Fin.cases with
      | zero => exact haM 0 0
      | succ i => exact t.preservesDivisors a (hdS a haM) i
    · intro x y
      let x' := reorder er x
      let y' := reorder ec y
      have hperm : pairingValue M x' y' = pairingValue B x y := by
        unfold pairingValue
        calc
          _ = ∑ i, ∑ j, B (er i) j*x (er i)*y j :=
            Finset.sum_congr rfl fun i _ => Equiv.sum_comp ec (fun j => B (er i) j*x (er i)*y j)
          _ = _ := Equiv.sum_comp er (fun i => ∑ j, B i j*x i*y j)
      rw [← hperm, pivot_identity M c r hc hr, Fin.sum_univ_succ]
      change _ + pairingValue S (fun i => x' i.succ) (fun j => y' j.succ) = _
      rw [t.pairing]
      rfl

/-- Convert a diagonalization of the actual multiplication matrix in any
supplied public basis into diagonal coordinates for the prescribed readout. -/
noncomputable def smithReadoutCoordinates {A : Type*} [CommRing A] [Algebra R A]
    {n : ℕ} (Λ : A →ₗ[R] R) (u : Module.Basis (Fin n) R A)
    (t : SmithPairing (fun i j => Λ (u i*u j))) : ReadoutCoordinates Λ n where
  left := u.equivFun.trans t.left
  right := u.equivFun.trans t.right
  weight := t.weight
  pairing x y := by
    simp only [LinearEquiv.trans_apply]
    rw [← t.pairing]
    conv_lhs => rw [← u.sum_equivFun x, ← u.sum_equivFun y]
    simp only [pairingValue, Finset.mul_sum, Finset.sum_mul, map_sum, smul_mul_assoc,
      mul_smul_comm, map_smul, smul_eq_mul]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => by ring

#print axioms word_divisibility_total
#print axioms smith_pairing_exists
#print axioms smithReadoutCoordinates

end Paper7.AlgebraCapacity
