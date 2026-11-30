import Paper7.MarkedEqualityOwnership

/-! Apply the unshortened frozen Appendix D recursion to the actual marked
equality-tree network. All creation representatives, omitted modes, unit
interpolation and rational Hermite cancellation remain inside the same Run.
The final unused-variable multiplication is part of the source interface. -/

namespace Paper7.NativeHardPins.MarkedShadow
open Sparse DefinitionalCNF MarkedFrozen NativeNetwork NativeShadow NativeOrder
open NativeBlocks TruncatedProbeMenu NativeCauchy MvPolynomial
open scoped BigOperators Polynomial Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : CNF V} (P : Ports F) (M : Finset V)
variable {f : Polynomial Base} (hf : f.Monic) (hd : 0<f.natDegree) {ell H p : ℕ}
variable (T : Run (source hf hd ell (Index M)) H p (net (R:=Coeff f ell) P M))

noncomputable def output : MvPolynomial (Index M) (QCoeff f ell) :=
  MvPolynomial.map (toRational f ell) (freeFactor (R:=Coeff f ell) P M)*T.execute

theorem homogeneous (m : M) : (output P M hf hd T).IsWeightedHomogeneous (axis M m) 1 := by
  have hrun := run_blocks (twoBasis hf hd ell) (toRational f ell) (axis M m)
    T (oldCharge P M m) (fun _=>0) (local_left P M m) (local_right P M m)
  have total : (∑v:(net (R:=Coeff f ell) P M).V,oldCharge P M m v)=
      if P.degree m.val=0 then 0 else 1 := by
    convert total_charge P M m using 1
  rw [total,Finset.sum_const_zero,add_zero] at hrun
  have hfree := mapped (toRational f ell) (axis M m) (unused_homogeneous (R:=Coeff f ell) P M m)
  have both := hfree.mul hrun
  by_cases zero : P.degree m.val=0
  · simpa only [if_pos zero,add_zero] using both
  · simpa only [if_neg zero,zero_add] using both

theorem sound : ∃E : MvPolynomial (Index M) (Coeff f ell),
    output P M hf hd T=MvPolynomial.map (toRational f ell) (fullPolynomial (R:=Coeff f ell) (F:=F) M)+
      (2:MvPolynomial (Index M) (QCoeff f ell))^(p+1)*MvPolynomial.map (toRational f ell) E := by
  obtain ⟨E,hE⟩ := T.sound
  change T.execute=MvPolynomial.map (toRational f ell) (contraction (net (R:=Coeff f ell) P M))+
    (2:MvPolynomial (Index M) (QCoeff f ell))^(p+1)*MvPolynomial.map (toRational f ell) E at hE
  refine ⟨freeFactor (R:=Coeff f ell) P M*E,?_⟩
  rw [output,hE,←direct P M]
  simp only [map_mul]
  ring

theorem coefficient_error : ∃E : MvPolynomial (Index M) (Coeff f ell),∀m : Index M→₀ℕ,
    coeff m (output P M hf hd T)=
      toRational f ell (coeff m (fullPolynomial (R:=Coeff f ell) (F:=F) M))+
        (2:QCoeff f ell)^(p+1)*toRational f ell (coeff m E) := by
  obtain ⟨E,hE⟩ := sound P M hf hd T
  refine ⟨E,fun m=>?_⟩
  have h := congrArg (coeff m) hE
  rw [show (2:MvPolynomial (Index M) (QCoeff f ell))=C 2 from (map_ofNat C 2).symm,
    ←map_pow,coeff_add,coeff_C_mul,coeff_map,coeff_map] at h
  exact h

theorem all_coordinates : ∃E : MvPolynomial (Index M) (Coeff f ell),
    ∀(m : Index M→₀ℕ)(i j : ℕ),
      uv (hf.map rationalMap) ell i j (coeff m (output P M hf hd T))=
        rationalMap (uv hf ell i j (coeff m (fullPolynomial (R:=Coeff f ell) (F:=F) M)))+
          (2:ℚ)^(p+1)*rationalMap (uv hf ell i j (coeff m E)) := by
  obtain ⟨E,hE⟩ := coefficient_error P M hf hd T
  refine ⟨E,fun m i j=>?_⟩
  let γ := uvAdd (hf.map rationalMap) ell i j
  have h := congrArg γ (hE m)
  have scale (v : QCoeff f ell) : (2:QCoeff f ell)^(p+1)*v=(2^(p+1):ℕ) • v := by simp
  rw [map_add,scale,map_nsmul] at h
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  change uv (hf.map rationalMap) ell i j _=uv (hf.map rationalMap) ell i j _+
    _*uv (hf.map rationalMap) ell i j _ at h
  rw [←uv_rational hf ell i j (coeff m (fullPolynomial (R:=Coeff f ell) (F:=F) M)),
    ←uv_rational hf ell i j (coeff m E)]
  exact h

theorem scalar_error : ∃E : MvPolynomial (Index M) Base,
    scalar (hf.map rationalMap) ell (output P M hf hd T)-
      MvPolynomial.map rationalMap (scalar hf ell (fullPolynomial (R:=Coeff f ell) (F:=F) M))=
        (2:MvPolynomial (Index M) ℚ)^(p+1)*MvPolynomial.map rationalMap E := by
  obtain ⟨E,hE⟩ := all_coordinates P M hf hd T
  refine ⟨scalar hf ell E,?_⟩
  ext m
  rw [show (2:MvPolynomial (Index M) ℚ)=C 2 from (map_ofNat C 2).symm,
    ←map_pow,coeff_sub,coeff_C_mul,coeff_map,coeff_map,scalar_coeff,scalar_coeff,scalar_coeff]
  linear_combination hE m 0 0

end Paper7.NativeHardPins.MarkedShadow
#print axioms Paper7.NativeHardPins.MarkedShadow.homogeneous
#print axioms Paper7.NativeHardPins.MarkedShadow.all_coordinates
#print axioms Paper7.NativeHardPins.MarkedShadow.scalar_error
