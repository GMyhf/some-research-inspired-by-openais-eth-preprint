import Paper7.AlgebraCanonicalTensor
import Paper7.AlgebraCanonicalLayers
import Paper7.AlgebraCanonicalPadic

/-! Exact surviving layers for independent copies of the selected raw
matrix, including the two-adic Smith form and its word/jet consequences. -/

namespace Paper7.CanonicalLift

open AlgebraCapacity Filtered
open scoped BigOperators Matrix

variable {R K : Type*} [CommRing R] [Field K]

structure SquareForm {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I R) (w : I→R) where
  outer : Matrix I I R
  inner : Matrix I I R
  oi : Matrix I I R
  ii : Matrix I I R
  oa : oi*outer=1
  ib : inner*ii=1
  equation : M=outer*Matrix.diagonal w*inner

theorem named_smith (φ : R→+*K) (h₂ : (2:K)=0) (hφ : ∀x, φ x≠0 → IsUnit x) (h b : ℕ) :
    Nonempty (SquareForm (selectedMatrix R h b)
      (fun i => if i.val=0 then (2:R)^beta h b else -(2:R)^creation h b)) := by
  obtain ⟨t,e,hw⟩ := selected_smith φ h₂ hφ h b
  let L : Matrix (Fin (q h)) (Fin (q h)) R := fun i j => t.outer i (e.symm j)
  let U : Matrix (Fin (q h)) (Fin (q h)) R := fun i j => t.inner (e.symm i) j
  let Li : Matrix (Fin (q h)) (Fin (q h)) R := fun i j => t.outerInv (e.symm i) j
  let Ui : Matrix (Fin (q h)) (Fin (q h)) R := fun i j => t.innerInv i (e.symm j)
  refine ⟨⟨L,U,Li,Ui,?_,?_,?_⟩⟩
  · ext i j
    have hh := congrFun (congrFun t.outer_left_inverse (e.symm i)) (e.symm j)
    simpa only [L,Li,Matrix.mul_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq] using hh
  · ext i j
    have hh := congrFun (congrFun t.inner_right_inverse (e.symm i)) (e.symm j)
    simpa only [U,Ui,Matrix.mul_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq] using hh
  · ext i j
    have hh := congrFun (congrFun t.full_decomposition i) j
    rw [hh,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,L,U]
    rw [←Equiv.sum_comp e.symm (fun z => t.outer i z*t.weight z*t.inner z j)]
    simp only [hw,Equiv.apply_symm_apply]

theorem product_smith (φ : R→+*K) (h₂ : (2:K)=0) (hφ : ∀x, φ x≠0 → IsUnit x) (h b n : ℕ) :
    Nonempty (SquareForm (tensorPower n (selectedMatrix R h b))
      (fun z => (-1:R)^(support z).card*(2:R)^price h b n (support z).card)) := by
  obtain ⟨t⟩ := named_smith φ h₂ hφ h b
  refine ⟨⟨tensorPower n t.outer,tensorPower n t.inner,tensorPower n t.oi,tensorPower n t.ii,?_,?_,?_⟩⟩
  · rw [←tensor_mul,t.oa,tensor_one]
  · rw [←tensor_mul,t.ib,tensor_one]
  · calc
      _=tensorPower n (t.outer*Matrix.diagonal _*t.inner) := congrArg (tensorPower n) t.equation
      _=_ := by rw [tensor_mul,tensor_mul,tensor_diag]; simp only [product_weight]

noncomputable def productWidth (h b n p : ℕ) : ℕ :=
  ∑ j : Fin (n+1), if price h b n j.val<p then n.choose j.val*(q h-1)^j.val else 0

theorem surviving_count (h b n p : ℕ) :
    Nat.card {z : Fin n→Fin (q h) // price h b n (support z).card<p}=productWidth h b n p := by
  classical
  let T := {z : Fin n→Fin (q h) // price h b n (support z).card<p}
  let E (z : T) : Fin (n+1) := ⟨(support z.1).card,by
    have hh := Finset.card_le_univ (support z.1); simpa using Nat.lt_succ_of_le hh⟩
  have hx (j : Fin (n+1)) : Nat.card {z : T // E z=j} =
      if price h b n j.val<p then n.choose j.val*(q h-1)^j.val else 0 := by
    by_cases hj : price h b n j.val<p
    · let F : {z : T // E z=j} ≃ Layer n (q h) j.val :=
        { toFun := fun z => ⟨z.1.1,congrArg Fin.val z.2⟩
          invFun := fun z => ⟨⟨z.1,by rw [z.2]; exact hj⟩,Fin.ext z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [if_pos hj,Nat.card_congr F,layer_card n (q h) j.val (Nat.two_pow_pos _)]
    · letI : IsEmpty {z : T // E z=j} := ⟨fun z => hj (by
        have hz : (support z.1.1).card=j.val := congrArg Fin.val z.2
        rw [←hz]; exact z.1.2)⟩
      simp [hj]
  change Nat.card T=_
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv E),Nat.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => hx j)

theorem product_rank {p : ℕ} (w : CoefficientWord R K p) (h b n : ℕ) :
    IsLeast {k | Factors (tensorPower n (selectedMatrix R h b)) k} (productWidth h b n p) := by
  classical
  obtain ⟨t⟩ := product_smith w.red (coefficient_two w) (coefficient_detect w) h b n
  letI := principal_of_field_quotient 2 w.red w.onto w.kernel p w.truncates
  let d (z : Fin n→Fin (q h)) : R := (-1:R)^(support z).card*(2:R)^price h b n (support z).card
  have he : {k | Factors (tensorPower n (selectedMatrix R h b)) k}={k | Factors (Matrix.diagonal d) k} := by
    ext k
    exact (congrArg (fun X => Factors X k) t.equation).to_iff.trans (split_iff _ _ _ _ t.oa t.ib _)
  have hz (z : Fin n→Fin (q h)) : d z≠0 ↔ price h b n (support z).card<p := by
    have hu : IsUnit ((-1:R)^(support z).card) := (isUnit_one.neg : IsUnit (-1:R)).pow _
    have heq : d z=0 ↔ (2:R)^price h b n (support z).card=0 := by
      constructor
      · intro hx
        apply hu.mul_right_injective
        simpa [d] using hx
      · intro hx; simp [d,hx]
    exact heq.not.trans (coefficient_visible w _)
  have hc : Nat.card {z // d z≠0}=productWidth h b n p := (Nat.card_congr
    (Equiv.subtypeEquivRight hz)).trans (surviving_count h b n p)
  rw [he,←hc]
  exact arbitrary_diagonal w.red (coefficient_detect w) d

theorem tensor_factor_map {S : Type*} [CommRing S] (φ : R→+*S) {h b n k : ℕ}
    (hf : Factors (tensorPower n (selectedMatrix R h b)) k) :
    Factors (tensorPower n (selectedMatrix S h b)) k := by
  have hm : (tensorPower n (selectedMatrix R h b)).map φ=tensorPower n (selectedMatrix S h b) := by
    ext; simp [tensorPower,selectedMatrix]
  obtain ⟨L,U,he⟩ := hf
  exact ⟨L.map φ,U.map φ,by rw [←hm,he,Matrix.map_mul]⟩

theorem product_jet_rank {p ell : ℕ} (w : CoefficientWord R K p) (hl : 0<ell) (h b n : ℕ) :
    IsLeast {k | Factors (tensorPower n (selectedMatrix (Jet R ell) h b)) k} (productWidth h b n p) := by
  have hr := product_rank w h b n
  exact ⟨tensor_factor_map (AdjoinRoot.of _) hr.1,fun _ hk => hr.2 (tensor_factor_map (jetConstant hl) hk)⟩

theorem padic_product_smith (h b n : ℕ) :
    Nonempty (SquareForm (tensorPower n (selectedMatrix ℤ_[2] h b))
      (fun z => (-1:ℤ_[2])^(support z).card*(2:ℤ_[2])^price h b n (support z).card)) := by
  apply product_smith (PadicInt.toZMod (p:=2)) (by decide)
  intro x hx
  apply (IsLocalRing.residue_ne_zero_iff_isUnit x).mp
  intro hz
  exact hx (by rw [PadicInt.toZMod_eq_residueField_comp_residue,RingHom.comp_apply,hz,map_zero])

#print axioms named_smith
#print axioms product_smith
#print axioms surviving_count
#print axioms product_rank
#print axioms product_jet_rank
#print axioms padic_product_smith

end Paper7.CanonicalLift
