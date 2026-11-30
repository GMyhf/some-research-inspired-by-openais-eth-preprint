import Paper7.AlgebraFrozenOrder

/-! The full coefficientwise claim in X, U and V simultaneously,
including the scalar-coordinate rational polynomial on the direct
network. -/

namespace Paper7.NativeOrder

open TruncatedProbeMenu NativeCauchy NativeShadow NativeNetwork AlgebraCapacity Polynomial
open scoped Polynomial BigOperators

noncomputable def uvAdd {B:Type} [CommRing B] {f:B[X]} (hf:f.Monic) (ell i j:ℕ) :
    Jet (AdjoinRoot f) ell→+B :=
  (quotientCoeff hf i).toAddMonoidHom.comp (quotientCoeff (monic_X_pow ell) j).toAddMonoidHom

variable {X:Type} {f:Base[X]} (hf:f.Monic) (hd:0<f.natDegree) {ell H p:ℕ}
    {N:Net (MvPolynomial X (Coeff f ell))} (T:Run (source hf hd ell X) H p N)

theorem all_coordinates :
    ∃E:MvPolynomial X (Coeff f ell),∀(m:X→₀ℕ)(i j:ℕ),
      uv (hf.map rationalMap) ell i j (MvPolynomial.coeff m T.execute)=
        rationalMap (uv hf ell i j (MvPolynomial.coeff m (contraction N)))+
        (2:ℚ)^(p+1)*rationalMap (uv hf ell i j (MvPolynomial.coeff m E)) := by
  obtain ⟨E,hE⟩:=coefficient_shadow hf hd T
  refine ⟨E,fun m i j=>?_⟩
  let γ:=uvAdd (hf.map rationalMap) ell i j
  have eq:=congrArg γ (hE m)
  have scale (v:QCoeff f ell) : (2:QCoeff f ell)^(p+1)*v=(2^(p+1):ℕ) • v := by simp
  rw [map_add,scale,map_nsmul] at eq
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at eq
  change uv (hf.map rationalMap) ell i j _=uv (hf.map rationalMap) ell i j _+_*uv (hf.map rationalMap) ell i j _ at eq
  rw [←uv_rational hf ell i j (MvPolynomial.coeff m (contraction N)),←uv_rational hf ell i j (MvPolynomial.coeff m E)]
  exact eq

noncomputable def scalar {B:Type} [CommRing B] {f:B[X]} (hf:f.Monic) (ell:ℕ)
    (P:MvPolynomial X (Jet (AdjoinRoot f) ell)) : MvPolynomial X B :=
  ∑m∈P.support,MvPolynomial.monomial m (uv hf ell 0 0 (MvPolynomial.coeff m P))

theorem scalar_coeff {B:Type} [CommRing B] {f:B[X]} (hf:f.Monic) (ell:ℕ)
    (P:MvPolynomial X (Jet (AdjoinRoot f) ell)) (m:X→₀ℕ) :
    MvPolynomial.coeff m (scalar hf ell P)=uv hf ell 0 0 (MvPolynomial.coeff m P) := by
  classical
  rw [scalar,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i nm
    rw [MvPolynomial.notMem_support_iff.mp nm]
    exact (uvAdd hf ell 0 0).map_zero.symm

theorem scalar_shadow :
    ∃E:MvPolynomial X Base,
      scalar (hf.map rationalMap) ell T.execute-
        MvPolynomial.map rationalMap (scalar hf ell (contraction N))=
        (2:MvPolynomial X ℚ)^(p+1)*MvPolynomial.map rationalMap E := by
  obtain ⟨e,he⟩:=all_coordinates hf hd T
  refine ⟨scalar hf ell e,?_⟩
  ext m
  rw [show (2:MvPolynomial X ℚ)=MvPolynomial.C (2:ℚ) from (map_ofNat MvPolynomial.C 2).symm,←map_pow,
    MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,MvPolynomial.coeff_map,
    scalar_coeff,scalar_coeff,scalar_coeff]
  linear_combination he m 0 0

#print axioms all_coordinates
#print axioms scalar_coeff
#print axioms scalar_shadow

end Paper7.NativeOrder
