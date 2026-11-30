import Paper7.AlgebraNativeRowPoles

/-! The printed truncated reciprocal and quotient jets. Their finite
polynomial computation is linear in the supplied ordinates, and its
uncombined row is exactly the previously verified Hermite recovery. -/

namespace Paper7.NativeRow

open TruncatedProbeMenu NativeCauchy NativeMesh NativeChart NativeBudget Polynomial Finset
open scoped Polynomial BigOperators

variable {a u M : ℕ} {A R : Type} [CommRing A] [CommRing R]

noncomputable def jets (κ : Base→+*A) (t : Points a u)
    (data : Fin (count (height M u) t)→A) : A[X] :=
  NativeBasis.cut (count (height M u) t)
    ((∑j,C (data j)*X^j.val)*
      (NativeBasis.reciprocal (localMask t (height M u)) (count (height M u) t)).map κ)

theorem jets_expand (κ : Base→+*A) (t : Points a u)
    (data : Fin (count (height M u) t)→A) :
    jets κ t data=∑j,data j • (piece t (height M u) j.val).map κ := by
  let n := count (height M u) t
  let Q := (NativeBasis.reciprocal (localMask t (height M u)) n).map κ
  have expand : (∑j : Fin n,C (data j)*X^j.val)*Q=∑j : Fin n,data j • (X^j.val*Q) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [smul_eq_C_mul,mul_assoc]
  change (modByMonicHom ((X : A[X])^n)) ((∑j : Fin n,C (data j)*X^j.val)*Q)=_
  rw [expand,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul]
  congr 1
  simp only [piece,NativeBasis.cut,Polynomial.map_modByMonic _ ((monic_X (R:=Base)).pow _),
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,modByMonicHom_apply,n,Q]

theorem jets_map (κ : Base→+*A) (φ : A→+*R) (t : Points a u)
    (data : Fin (count (height M u) t)→A) :
    (jets κ t data).map φ=jets (φ.comp κ) t (φ ∘ data) := by
  simp only [jets,NativeBasis.cut,Polynomial.map_modByMonic _ ((monic_X (R:=A)).pow _),
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_mul,Polynomial.map_sum,
    Polynomial.map_C,Polynomial.map_map,Function.comp_apply]

theorem jets_eval (κ : Base→+*A) (t : Points a u)
    (data : Fin (count (height M u) t)→A) (z : A) :
    (jets κ t data).eval z=∑j : Fin (count (height M u) t),(jets κ t data).coeff j.val*z^j.val := by
  have h := sum_modByMonic_coeff (p:=((∑j,C (data j)*X^j.val)*
      (NativeBasis.reciprocal (localMask t (height M u)) (count (height M u) t)).map κ))
    ((monic_X (R:=A)).pow (count (height M u) t))
    (show ((X : A[X])^(count (height M u) t)).degree ≤ (count (height M u) t : ℕ) by
      exact degree_X_pow_le _)
  have e := congrArg (fun P : A[X]=>P.eval z) h
  simpa only [jets,NativeBasis.cut,eval_finset_sum,eval_monomial] using e.symm

theorem active_expanded (t : Points a u) (j : Fin (count (height M u) t)) :
    activeRow M t j=(NativeBasis.mask value (count (height M u)) t).eval 0*
      ((piece t (height M u) j.val).map rationalMap).eval (-value t/period a) := by
  rw [activeRow,NativeBasis.origin_weight _ _ _ _ _ (period_ne a),NativeBasis.basis,
    eval_mul,eval_comp,←piece_map]
  congr 1
  congr 1
  simp only [NativeBasis.backward,eval_mul,eval_C,eval_sub,eval_X,zero_sub,div_eq_mul_inv,mul_comm]

variable [Algebra ℚ R]

theorem quotient_row (t : Points a u) (data : Fin (count (height M u) t)→R) :
    (∑j,algebraMap ℚ R (coefficient M t j)*
      (jets ((algebraMap ℚ R).comp rationalMap) t data).coeff j.val)=
      ∑j,algebraMap ℚ R (activeRow M t j)*data j := by
  let κ := (algebraMap ℚ R).comp rationalMap
  let e := (NativeBasis.mask value (count (height M u)) t).eval 0
  let z := -value t/period a
  have first : (∑j,algebraMap ℚ R (coefficient M t j)*(jets κ t data).coeff j.val)=
      algebraMap ℚ R e*(jets κ t data).eval (algebraMap ℚ R z) := by
    rw [jets_eval,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [coefficient,map_mul,map_pow,e,z]
    ring
  rw [first,jets_expand,eval_finset_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_smul,smul_eq_mul,active_expanded,map_mul]
  have ev : ((piece t (height M u) j.val).map κ).eval (algebraMap ℚ R z)=
      algebraMap ℚ R (((piece t (height M u) j.val).map rationalMap).eval z) := by
    dsimp only [κ]
    rw [←Polynomial.map_map,eval_map,eval₂_at_apply]
  rw [ev]
  ring

#print axioms jets_map
#print axioms quotient_row

end Paper7.NativeRow
