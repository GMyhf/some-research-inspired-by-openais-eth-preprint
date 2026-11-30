import Paper7.AlgebraMultiaffine
import Paper7.AlgebraAdaptive
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Exact digit law for maximal primitive supports; ignored coordinates
are retained in the probability space and explicitly averaged out. -/

namespace Paper7.Multiaffine
open SmallBall
open scoped BigOperators

def oneIndex : (n : ℕ) → Indices (List.replicate n 1)
  | 0 => ()
  | n+1 => (0,oneIndex n)

def thin {S : Type*} : {n : ℕ} → (p : Mask n) → Points S n → Points S (degree p)
  | 0, _, x => x
  | _+1, (false,p), (_,x) => thin p x
  | _+1, (true,p), (y,x) => (y,thin p x)

theorem average_thin {S : Type*} [Fintype S] [Nonempty S] {n : ℕ}
    (p : Mask n) (f : Points S (degree p) → ℚ) :
    avg (fun x : Points S n => f (thin p x))=avg f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨b,p⟩
    cases b
    · change avg (fun x : (Fin 1→S) × Points S n=>f (thin p x.2))=avg f
      rw [avg_product]
      simp only [ih,avg_const]
    · change avg (fun x : (Fin 1→S) × Points S n=>f (x.1,thin p x.2))=
        avg (fun x : (Fin 1→S) × Points S (degree p)=>f x)
      rw [avg_product,avg_product]
      apply congrArg avg
      funext y
      exact ih p (fun x=>f (y,x))

theorem factor_thin {S R : Type*} [Monoid R] (φ : S → R) {n : ℕ}
    (p : Mask n) (x : Points S n) :
    factor φ p x=pivotProduct φ (List.replicate (degree p) 1) (oneIndex _) (thin p x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨b,p⟩;rcases x with ⟨y,x⟩
    cases b <;> simp [factor,thin,degree,oneIndex,List.replicate_succ,pivotProduct,ih]

variable {O A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

theorem factor_tail (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T : ℕ) (lift : DVRWord O T → O)
    (hlift : ∀ z,Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z)=z)
    {n : ℕ} (p : Mask n) :
    chance (fun x => factor (digitMap φ hπ hφ T) p x=0)=
      exactTail (Nat.card (IsLocalRing.ResidueField O):ℚ)⁻¹ (degree p) T := by
  simp only [factor_thin,chance]
  rw [average_thin p (fun x : Points (DVRWord O T) (degree p)=>
    (mark (pivotProduct (digitMap φ hπ hφ T) (List.replicate (degree p) 1)
      (oneIndex _) x=0):ℚ))]
  change chance (fun x=>pivotProduct (digitMap φ hπ hφ T)
    (List.replicate (degree p) 1) (oneIndex _) x=0)=_
  simp only [pivot_product_zero_iff φ hπ hφ T lift hlift]
  simpa only [List.length_replicate] using pivot_geometric_tail _ _ T
    (digit_geometric_law hπ lift hlift) (List.replicate (degree p) 1) (oneIndex _)
    T le_rfl

def fullMask : (n : ℕ) → Mask n
  | 0 => ()
  | n+1 => (true,fullMask n)

@[simp] theorem degree_fullMask (n : ℕ) : degree (fullMask n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fullMask,degree,if_true,ih]

theorem tail_degree_mono (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T : ℕ) (lift : DVRWord O T → O)
    (hlift : ∀ z,Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z)=z) :
    Monotone (fun d=>exactTail (Nat.card (IsLocalRing.ResidueField O):ℚ)⁻¹ d T) := by
  apply monotone_nat_of_le_succ
  intro n
  have hp := factor_tail φ hπ hφ T lift hlift (n:=n+1) (false,fullMask n)
  have hq := factor_tail φ hπ hφ T lift hlift (n:=n+1) (true,fullMask n)
  simp only [degree,Bool.false_eq_true,if_false,if_true,Nat.add_zero,degree_fullMask] at hp hq
  rw [←hp,←hq]
  apply chance_mono
  rintro ⟨y,x⟩ hx
  simp only [factor,Bool.false_eq_true,if_false,one_mul] at hx
  simp only [factor,if_true,hx,mul_zero]

theorem primitive_small_ball (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T : ℕ) (lift : DVRWord O T → O)
    (hlift : ∀ z,Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z)=z)
    {n : ℕ} (c : Mask n → A) (p : Mask n) (hc : PrimitiveAt c p) :
    chance (fun x=>φ π^T∣value (fun z=>φ (lift z)) n c x)≤
      exactTail (Nat.card (IsLocalRing.ResidueField O):ℚ)⁻¹ (degree p) T := by
  classical
  by_cases hz : T=0
  · subst T
    simp [chance,mark,avg_const,exactTail]
  let I := IsLocalRing.maximalIdeal A^T
  have hI : I≠⊤ := by
    intro e
    have le := (IsLocalRing.maximalIdeal A).pow_le_self hz
    change I≤IsLocalRing.maximalIdeal A at le
    rw [e] at le
    exact (Ideal.IsMaximal.ne_top (inferInstance : (IsLocalRing.maximalIdeal A).IsMaximal))
      (top_le_iff.mp le)
  letI : Nontrivial (DVRWord A T) := Ideal.Quotient.nontrivial hI
  let mk := Ideal.Quotient.mk I
  letI : IsLocalRing (DVRWord A T) := IsLocalRing.of_surjective' mk Ideal.Quotient.mk_surjective
  letI : IsLocalHom mk := IsLocalHom.of_surjective mk Ideal.Quotient.mk_surjective
  have hcp : PrimitiveAt (fun q=>mk (c q)) p := by
    refine ⟨mk.isUnit_map hc.1,fun q hq hn hu=>hc.2 q hq hn ?_⟩
    exact isUnit_of_map_unit mk _ hu
  have hb := maximal_product (digitMap φ hπ hφ T) n (fun q=>mk (c q)) p hcp ⊥
  have eval_map (x : Points (DVRWord O T) n) :
      mk (value (fun z=>φ (lift z)) n c x)=
        value (digitMap φ hπ hφ T) n (fun q=>mk (c q)) x := by
    have hm (z : DVRWord O T) : mk (φ (lift z))=digitMap φ hπ hφ T z :=
      congrArg (digitMap φ hπ hφ T) (hlift z)
    simpa only [hm] using value_map mk (fun z=>φ (lift z)) n c x
  have he (x : Points (DVRWord O T) n) :
      φ π^T∣value (fun z=>φ (lift z)) n c x ↔
        value (digitMap φ hπ hφ T) n (fun q=>mk (c q)) x=0 := by
    rw [←eval_map,word_zero_iff hφ]
  simp only [Submodule.mem_bot] at hb
  change chance (fun x : Points (DVRWord O T) n=>φ π^T∣value (fun z=>φ (lift z)) n c x)≤_
  simp_rw [he]
  rw [←factor_tail φ hπ hφ T lift hlift p,chance_mass,chance_mass]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _)

#print axioms average_thin
#print axioms factor_tail
#print axioms tail_degree_mono
#print axioms primitive_small_ball
end Paper7.Multiaffine
