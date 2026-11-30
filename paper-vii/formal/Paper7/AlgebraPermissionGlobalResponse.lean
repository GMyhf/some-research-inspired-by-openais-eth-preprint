import Paper7.AlgebraPermissionJointStates
import Paper7.AlgebraPermissionModularWord

/-! A single nonlinear response can depend on products originating at many
coordinates of one printed route. The common original-sign split is derived
from physical full-word ownership and its actual live assignments. -/

namespace Paper7.PermissionGlobalResponse

open Finset PermissionDegree WordRestriction
open scoped Classical BigOperators

variable {N k K u s m : ℕ} {A R L F : Type} [Fintype A] [DecidableEq A]
  [CommRing R] [Field L] [Field F] (src : Source N k K u A) (word : CopyCuts.Port N K → HeavyWords.Word u A)
  (owned : ∀ v, word (pin src v) = src.words v.2) (coord : Fin s → Fin (u+1))

abbrev Factors (word : CopyCuts.Port N K → HeavyWords.Word u A) (coord : Fin s → Fin (u+1)) (H : Type) :=
  (j : Fin s) → (h : A) → ({v : CopyCuts.Port N K // word v (coord j) = h} → Bool) → H

variable (c : Fin m→L) (a : Fin m→Fin s→L) (f : (Fin m→L)→L) (family : Factors word coord L)

noncomputable def degree := (PermissionJointStates.image c a
  (fun x y => entrances word coord family (setting src x y))).card-1

include owned in
theorem field (root : Fin N) (large : 2 ≤ N) (φ : R →+* L) (ψ : R →+* F) (inj : Function.Injective φ)
    (out : Input N K → R) (exact : ∀ x y, φ (out (setting src x y)) =
      f (PermissionJointStates.observe c a (entrances word coord family (setting src x y)))) :
    (((2 : F) = 0) → Parity src root (ψ ∘ out) → 2^k ≤ (s+degree src word coord c a family).choose
      (degree src word coord c a family)) ∧
    (Promised src root (ψ ∘ out) → k.choose (k/2) ≤ (s+degree src word coord c a family).choose
      (degree src word coord c a family)) := by
  obtain ⟨P,deg,obs⟩ := PermissionJointStates.actual c a
    (fun x y => entrances word coord family (setting src x y)) f
  exact PermissionDegree.original src word owned coord family root large φ ψ inj out P deg
    (fun x y => (exact x y).trans (obs x y).symm)

variable (w p : ℕ) (fword : ZMod (2^(w+1)) → ZMod (2^(p+1))) (ints : Factors word coord ℤ)

def reduce (p : ℕ) : ZMod (2^(p+1)) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) _

noncomputable def bit (z : Input N K) : ZMod 2 :=
  reduce p (fword (∑ j, ((entrances word coord ints z j : ℤ) : ZMod (2^(w+1)))))

include owned in
theorem modular (root : Fin N) (large : 2 ≤ N) :
    let D := PermissionModularWord.cutoff w (p+1)
    (Parity src root (bit word coord w p fword ints) → 2^k ≤ (s+D).choose D) ∧
    (Promised src root (bit word coord w p fword ints) → k.choose (k/2) ≤ (s+D).choose D) := by
  dsimp only
  obtain ⟨l,r,real⟩ := realized src word owned coord ints
  let Ix := PermissionModularWord.Index s w (p+1)
  let B : Matrix (Side k) Ix ℤ := fun x i => PermissionModularWord.sender w (p+1) l i x
  let V : Matrix Ix (Side k) ℤ := fun i y => PermissionModularWord.receiver w (p+1) fword r i y
  let W := B*V
  let φ := Int.castRingHom ℚ
  let ψ := Int.castRingHom (ZMod 2)
  have inj : Function.Injective φ := Int.cast_injective
  have two : (2 : ZMod 2) = 0 := by decide
  have residues (x y : Side k) : ψ (W x y) = bit word coord w p fword ints (setting src x y) := by
    have h := PermissionModularWord.separated w (p+1) fword l r (Nat.succ_pos _) x y
    have residue := congrArg (reduce p) h
    rw [map_intCast] at residue
    change _ = reduce p (fword (∑ j, ((entrances word coord ints (setting src x y) j : ℤ) : ZMod _)))
    simp_rw [real,Int.cast_mul]
    exact residue
  have rank : (φ.mapMatrix W).rank ≤ (s+PermissionModularWord.cutoff w (p+1)).choose
        (PermissionModularWord.cutoff w (p+1)) := by
    change (φ.mapMatrix (B*V)).rank ≤ _
    have fac : φ.mapMatrix (B*V) = B.map φ * V.map φ := by
      ext x y
      change φ (∑ i, B x i * V i y) = ∑ i, φ (B x i) * φ (V i y)
      simp only [map_sum,map_mul]
    rw [fac]
    exact ((Matrix.rank_mul_le_left ..).trans (B.map φ).rank_le_card_width).trans
      (PermissionModularWord.size ..)
  constructor
  · intro correct
    have h := SwitchRank.integral_rank φ ψ inj two (fun _ : Fin k => true) W (fun x y =>
      (residues x y).trans ((correct x y).trans (congrArg (fun n : ℕ => (n : ZMod 2)) (models src root large x y))))
    simpa only [h,Fintype.card_fin] using rank
  · intro promise
    have h := DecisionMinor.rank_lower φ ψ inj (fun _ : Fin k => true) (k/2) W (fun x y =>
      (residues _ _).trans ((promise x y).trans (congrArg (fun n : ℕ => (n : ZMod 2)) (models src root large _ _))))
    simpa only [Fintype.card_fin] using h.trans rank

#print axioms field
#print axioms modular

end Paper7.PermissionGlobalResponse
