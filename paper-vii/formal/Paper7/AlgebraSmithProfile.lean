import Paper7.AlgebraInnerRank

/-! The image cardinality, length filtration and invariance of the
visible Smith counts. Images are computed by actual matrix-vector maps. -/

namespace Paper7.Filtered.WordSmith

open AlgebraCapacity SmallBall
open scoped BigOperators Matrix

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {π : O} {p m n : ℕ} {P : Matrix (Fin m) (Fin n) (DVRWord O p)}

theorem length_succ (t : WordSmith π p P) (s : ℕ) :
    t.lengthAt (s+1)=t.lengthAt s+t.visible (s+1) := by
  classical
  simp only [lengthAt,visible,← mass_card,mass,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t.exponent i<s+1 <;> simp [mark,h] <;> omega

theorem length_sum (t : WordSmith π p P) (s : ℕ) :
    t.lengthAt s=∑ a ∈ Finset.range s, t.visible (a+1) := by
  induction s with
  | zero => simp [lengthAt]
  | succ s ih => rw [length_succ,Finset.sum_range_succ,ih]

theorem visible_invariant (hπ : Irreducible π) (t u : WordSmith π p P) (s : ℕ) (hs0 : 0<s) (hs : s≤p) :
    t.visible s=u.visible s := (t.inner_rank hπ s hs0 hs).unique (u.inner_rank hπ s hs0 hs)

theorem mapped_weight_action (hπ : Irreducible π) (t : WordSmith π p P) (s : ℕ) (hs : s≤p)
    (i : Fin t.k) (x y : DVRWord O s) :
    truncate (O:=O) hs (t.weight i)*x=truncate (O:=O) hs (t.weight i)*y ↔
      truncate (O:=O) (Nat.sub_le s (t.exponent i)) x = truncate (O:=O) (Nat.sub_le s (t.exponent i)) y := by
  let f := truncate (O:=O) hs
  let u := Units.map f.toMonoidHom (t.unit i)
  have hw : f (t.weight i) = Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^s) (π^t.exponent i)*(↑u : DVRWord O s) := by
    rw [t.coefficient,map_mul]; rfl
  change f _*x = f _*y ↔ _
  rw [hw]
  have h := doubly_scaled_visibility (p:=s) (a:=t.exponent i) (b:=0) hπ u 1 x y
  simpa only [pow_zero,map_one,Units.val_one,mul_one,add_zero] using h

/-- Exact cardinality of the true image of N on all free input vectors at
precision s, even for singular or rectangular N and missing directions. -/
theorem image_card [Finite (IsLocalRing.ResidueField O)] (hπ : Irreducible π)
    (t : WordSmith π p P) (s : ℕ) (hs : s≤p) :
    Nat.card (Set.range ((P.map (truncate (O:=O) hs)).mulVec)) =
      Nat.card (IsLocalRing.ResidueField O)^t.lengthAt s := by
  classical
  let f := truncate (O:=O) hs
  let L := t.outer.map f
  let B := t.inner.map f
  let ui := t.outerInv.map f
  let vi := t.innerInv.map f
  let w i := f (t.weight i)
  have ho : ui*L=1 := by
    change t.outerInv.map f*t.outer.map f=1
    rw [← Matrix.map_mul,t.outer_left_inverse,Matrix.map_one _ (map_zero f) (map_one f)]
  have hi : B*vi=1 := by
    change t.inner.map f*t.innerInv.map f=1
    rw [← Matrix.map_mul,t.inner_right_inverse,Matrix.map_one _ (map_zero f) (map_one f)]
  have hM : P.map f=L*Matrix.diagonal w*B := by
    calc
      _ = (t.outer*Matrix.diagonal t.weight*t.inner).map f := congrArg (fun X => X.map f) t.full_decomposition
      _ = _ := by simp only [Matrix.map_mul,Matrix.diagonal_map (map_zero f)]; rfl
  let record' (x : Fin n → DVRWord O s) (i : Fin t.k) := truncate (O:=O) (Nat.sub_le s (t.exponent i)) ((B*ᵥ x) i)
  have heq x y : (P.map f)*ᵥx=(P.map f)*ᵥy ↔ record' x=record' y := by
    rw [hM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have inj : Function.Injective L.mulVec := by
      intro a d had
      have hu := congrArg ui.mulVec had
      change ui*ᵥ(L*ᵥa)=ui*ᵥ(L*ᵥd) at hu
      simpa only [Matrix.mulVec_mulVec,ho,Matrix.one_mulVec] using hu
    rw [inj.eq_iff,funext_iff,funext_iff]
    exact forall_congr' (fun i => by
      simp only [Matrix.mulVec_diagonal,record',w]
      exact t.mapped_weight_action hπ s hs i _ _)
  have sur : Function.Surjective record' := by
    intro v
    choose b hb using fun i => Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right
      (Nat.sub_le s (t.exponent i))) (v i)
    refine ⟨vi*ᵥb,?_⟩
    funext i
    change truncate _ ((B*ᵥ(vi*ᵥb)) i) = _
    rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
    exact hb i
  rw [Nat.card_congr (rangeEquivOfKernel _ _ heq sur)]
  change Nat.card ((i : Fin t.k) → DVRWord O (s-t.exponent i))=_
  simp only [Nat.card_pi,dvr_word_card,Finset.prod_pow_eq_pow_sum,lengthAt]

#print axioms length_succ
#print axioms length_sum
#print axioms visible_invariant
#print axioms image_card

end Paper7.Filtered.WordSmith
