import Paper7.FinitePrecisionSmithDiagonal
import Paper7.AlgebraSmithObservation

/-! The image at each supplied precision determines the multiplicities of
every visible Smith direction, independently of the integral lift. -/
namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix

private theorem narrow_zero {p k : ℕ} (hk : k≤p) (z : Word p) :
    narrow hk z=0 ↔ k≤order z := by
  have e : narrow hk z=(z.val : Word k) := by
    simpa only [ZMod.natCast_zmod_val] using (map_natCast (narrow hk) z.val)
  rw [e,ZMod.natCast_eq_zero_iff]
  exact pow_dvd_iff_le p z.val k hk

theorem scalar_visibility (k s : ℕ) (x y : Word k) :
    (2 : Word k)^s*x=(2 : Word k)^s*y ↔ narrow (Nat.sub_le k s) x=narrow (Nat.sub_le k s) y := by
  by_cases hs : s≤k
  · rw [←sub_eq_zero,←mul_sub,annihilator hs,power_dvd_word (Nat.sub_le k s),←narrow_zero,
      map_sub,sub_eq_zero]
  · have zero : (2 : Word k)^s=0 := pow_eq_zero_of_le (by omega : k≤s)
        (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^k))
    rw [zero,zero_mul,zero_mul]
    have e : k-s=0 := by omega
    haveI : Subsingleton (Word (k-s)) := e ▸ (inferInstanceAs (Subsingleton (ZMod 1)))
    exact iff_of_true rfl (Subsingleton.elim _ _)

private theorem narrow_onto {p k : ℕ} (hk : k≤p) : Function.Surjective (narrow hk) := by
  intro x
  exact ⟨(x.val : Word p),by rw [map_natCast,ZMod.natCast_zmod_val]⟩

/-- A split diagonal presentation. Nonzero integral diagonal factors may be
supplied before truncation. Their unit factors are absorbed into the split
coordinate matrices. -/
structure Presentation {R : Type*} [CommRing R] {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) where
  k : ℕ
  L : Matrix (Fin m) (Fin k) R
  U : Matrix (Fin k) (Fin m) R
  C : Matrix (Fin k) (Fin n) R
  W : Matrix (Fin n) (Fin k) R
  exponents : Fin k → ℕ
  left : U*L=1
  right : C*W=1
  equality : B=L*Matrix.diagonal (fun i => (2:R)^exponents i)*C

def Presentation.map {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ} {B : Matrix (Fin m) (Fin n) R}
    (S₀ : Presentation B) (φ : R →+* S) : Presentation (B.map φ) where
  k:=S₀.k
  L:=S₀.L.map φ
  U:=S₀.U.map φ
  C:=S₀.C.map φ
  W:=S₀.W.map φ
  exponents:=S₀.exponents
  left:=by rw [←Matrix.map_mul,S₀.left,Matrix.map_one _ (map_zero φ) (map_one φ)]
  right:=by rw [←Matrix.map_mul,S₀.right,Matrix.map_one _ (map_zero φ) (map_one φ)]
  equality:=by
    calc
      _ = (S₀.L*Matrix.diagonal (fun i => (2:R)^S₀.exponents i)*S₀.C).map φ := congrArg (fun M => Matrix.map M φ) S₀.equality
      _ = _ := by simp only [Matrix.map_mul,Matrix.diagonal_map (map_zero φ),map_pow,map_ofNat]

noncomputable def Certificate.presentation {p m n : ℕ} {B : Rect p m n} (T : Certificate B) : Presentation B where
  k:=T.form.k
  L:=T.form.outer
  U:=T.form.outerInv
  C:=T.form.inner
  W:=T.form.innerInv
  exponents:=T.exponent
  left:=T.form.outer_left_inverse
  right:=T.form.inner_right_inverse
  equality:=by simpa only [funext T.diagonal] using T.form.full_decomposition

theorem Presentation.image_card {p m n : ℕ} {B : Rect p m n} (T : Presentation B) :
    Nat.card (Set.range B.mulVec) = 2^(∑ i : Fin T.k, (p-T.exponents i)) := by
  classical
  let record_ (x : Fin n → Word p) (i : Fin T.k) :=
    narrow (Nat.sub_le p (T.exponents i)) ((T.C *ᵥ x) i)
  have eqs (x y : Fin n → Word p) : B *ᵥ x=B *ᵥ y ↔ record_ x=record_ y := by
    have expand (v : Fin n → Word p) : B *ᵥ v=T.L *ᵥ (Matrix.diagonal (fun i => (2 : Word p)^T.exponents i) *ᵥ (T.C *ᵥ v)) := by
      calc
        _ = (T.L*Matrix.diagonal (fun i => (2 : Word p)^T.exponents i)*T.C) *ᵥ v := congrArg (fun M : Rect p m n => M *ᵥ v) T.equality
        _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
    rw [expand x,expand y]
    have inj : Function.Injective T.L.mulVec := by
      intro a b h
      have e := congrArg T.U.mulVec h
      change T.U*ᵥ(T.L*ᵥa)=T.U*ᵥ(T.L*ᵥb) at e
      simpa only [Matrix.mulVec_mulVec,T.left,Matrix.one_mulVec] using e
    rw [inj.eq_iff,funext_iff,funext_iff]
    apply forall_congr'
    intro i
    simp only [Matrix.mulVec_diagonal,record_]
    exact scalar_visibility .. 
  have sur : Function.Surjective record_ := by
    intro a
    choose v hv using fun i => narrow_onto (Nat.sub_le p (T.exponents i)) (a i)
    refine ⟨T.W*ᵥv,?_⟩
    funext i
    change narrow _ ((T.C*ᵥ(T.W*ᵥv)) i)=_
    rw [Matrix.mulVec_mulVec,T.right,Matrix.one_mulVec]
    exact hv i
  rw [Nat.card_congr (Filtered.WordSmith.rangeEquivOfKernel _ _ eqs sur)]
  change Nat.card ((i : Fin T.k) → Word (p-T.exponents i))=_
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Word,ZMod.card,Finset.prod_pow_eq_pow_sum]

theorem same_lengths {p m n : ℕ} {B : Rect p m n} (T S : Presentation B) (j : ℕ) (hj : j≤p) :
    (∑ i : Fin T.k, (j-T.exponents i)) = ∑ i : Fin S.k, (j-S.exponents i) := by
  apply Nat.pow_right_injective (by decide : 1<2)
  exact (T.map (narrow hj)).image_card.symm.trans (S.map (narrow hj)).image_card

def multiplicityBelow {k : ℕ} (s : Fin k → ℕ) (j : ℕ) := (Finset.univ.filter (fun i => s i<j)).card

theorem length_step {k : ℕ} (s : Fin k → ℕ) (j : ℕ) :
    (∑ i : Fin k, (j+1-s i)) = (∑ i : Fin k, (j-s i))+multiplicityBelow s (j+1) := by
  rw [multiplicityBelow,Finset.card_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

theorem visible_invariant {p m n : ℕ} {B : Rect p m n} (T S : Presentation B) {j : ℕ} (hj : j≤p) :
    multiplicityBelow T.exponents j = multiplicityBelow S.exponents j := by
  cases j with
  | zero => simp [multiplicityBelow]
  | succ j =>
    have h := same_lengths T S (j+1) hj
    rw [length_step,length_step,same_lengths T S j (by omega)] at h
    exact Nat.add_left_cancel h

theorem lift_stability {R : Type*} [CommRing R] {p m n : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (T : Presentation A) (φ : R →+* Word p) {j : ℕ} (hj : j≤p) :
    multiplicityBelow T.exponents j = multiplicityBelow (canonical (A.map φ)).exponent j :=
  visible_invariant (T.map φ) (canonical (A.map φ)).presentation hj

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.Presentation.image_card
#print axioms Paper7.FinitePrecision.SmithDigits.lift_stability
