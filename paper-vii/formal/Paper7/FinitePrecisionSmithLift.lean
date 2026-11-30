import Paper7.FinitePrecisionSmithProfile

/-! Stability for actual integer diagonal factors, including zero and arbitrary
odd parts that only become units after passage to a finite residue ring. -/
namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix

structure IntegralDiagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) where
  k : ℕ
  L : Matrix (Fin m) (Fin k) ℤ
  U : Matrix (Fin k) (Fin m) ℤ
  C : Matrix (Fin k) (Fin n) ℤ
  W : Matrix (Fin n) (Fin k) ℤ
  factors : Fin k → ℤ
  left : U*L=1
  right : C*W=1
  equality : A=L*Matrix.diagonal factors*C

noncomputable def IntegralDiagonal.atWord {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (D : IntegralDiagonal A)
    (p : ℕ) : Presentation (A.map (Int.castRingHom (Word p))) := by
  let φ := Int.castRingHom (Word p)
  let a (i : Fin D.k) := φ (D.factors i)
  let unit (i : Fin D.k) := unitPart (a i)
  let inv (i : Fin D.k) := inversePart (a i)
  let exp (i : Fin D.k) := order (a i)
  let scale := Matrix.diagonal unit
  let unscale := Matrix.diagonal inv
  have hleft : D.U.map φ * D.L.map φ=1 := by rw [←Matrix.map_mul,D.left,Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hright : D.C.map φ * D.W.map φ=1 := by rw [←Matrix.map_mul,D.right,Matrix.map_one _ (map_zero φ) (map_one φ)]
  have cancel : unscale*scale=1 := by
    rw [show unscale*scale=Matrix.diagonal (fun i => inv i*unit i) from Matrix.diagonal_mul_diagonal ..]
    have e : (fun i => inv i*unit i)=(fun _ => (1 : Word p)) := by
      funext i
      exact (mul_comm ..).trans (unit_mul_inverse (a i))
    rw [e,Matrix.diagonal_one]
  have diagonal : scale*Matrix.diagonal (fun i => (2 : Word p)^exp i)=Matrix.diagonal a := by
    rw [show scale*Matrix.diagonal (fun i => (2 : Word p)^exp i)=Matrix.diagonal (fun i => unit i*(2 : Word p)^exp i) from Matrix.diagonal_mul_diagonal ..]
    congr 1
    funext i
    exact (mul_comm ..).trans (reconstruct (a i))
  refine ⟨D.k,D.L.map φ * scale,unscale*D.U.map φ,D.C.map φ,D.W.map φ,exp,?_,hright,?_⟩
  · calc
      _ = unscale * (D.U.map φ * D.L.map φ) * scale := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hleft,Matrix.mul_one,cancel]
  · calc
      _ = (D.L*Matrix.diagonal D.factors*D.C).map φ := congrArg (fun M => Matrix.map M φ) D.equality
      _ = D.L.map φ * Matrix.diagonal a * D.C.map φ := by
        simp only [Matrix.map_mul,Matrix.diagonal_map (map_zero φ)]
        rfl
      _ = _ := by rw [←diagonal];simp only [Matrix.mul_assoc]

theorem word_order_integral (p : ℕ) (a : ℤ) {j : ℕ} (hj : j≤p) :
    order (a : Word p)<j ↔ ¬(2 : ℤ)^j ∣ a := by
  rw [lt_iff_not_ge]
  have zero : narrow hj (a : Word p)=0 ↔ (2 : ℤ)^j ∣ a := by
    rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have powtest : narrow hj (a : Word p)=0 ↔ j≤order (a : Word p) := by
    have e : narrow hj (a : Word p)=(((a : Word p).val : ℕ) : Word j) := by
      simpa only [ZMod.natCast_zmod_val] using (map_natCast (narrow hj) ((a : Word p).val))
    rw [e,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_iff_le p _ j hj
  exact not_congr (powtest.symm.trans zero)

theorem integral_visible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (D : IntegralDiagonal A)
    {p j : ℕ} (hj : j≤p) :
    (Finset.univ.filter (fun i => ¬(2 : ℤ)^j ∣ D.factors i)).card =
    multiplicityBelow (canonical (A.map (Int.castRingHom (Word p)))).exponent j := by
  have e := visible_invariant (D.atWord p) (canonical (A.map (Int.castRingHom (Word p)))).presentation hj
  change multiplicityBelow (fun i => order (D.factors i : Word p)) j = multiplicityBelow (canonical (A.map (Int.castRingHom (Word p)))).exponent j at e
  rw [←e,multiplicityBelow]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,word_order_integral p _ hj]

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.integral_visible
