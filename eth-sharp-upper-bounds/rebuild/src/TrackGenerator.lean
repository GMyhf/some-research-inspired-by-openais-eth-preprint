import TrackedTable

/-!
An explicit synthetic service for the printed quadratic basis. One pass
shifts the coefficient vector by one, then divides by X-1 by suffix sums.
The remainder is linear; its coefficients are the two evaluations at 0
and 1. Each operation can run on p-bit residue words. This is a
generation identity, not an assertion of a compiled generator machine.
-/
noncomputable section
namespace SharpETH.Compact.TrackGenerator
open Polynomial Paper7.MainParity
open scoped BigOperators Polynomial

variable {R : Type} [CommRing R] [Nontrivial R]

def rotated (a : R[X]) : R[X] := a /ₘ X

def linearDigit (a : R[X]) : R[X] :=
  C (a.eval 0) + X * C ((rotated a).eval 1)

def split (a : R[X]) : R[X] :=
  rotated a /ₘ (X-C 1)

theorem quotient_remainder (a : R[X]) :
    a /ₘ (X*(X-C 1)) = split a ∧ a %ₘ (X*(X-C 1)) = linearDigit a := by
  let X₁ : R[X] := X-C 1
  have h₁ : X₁.Monic := monic_X_sub_C 1
  refine div_modByMonic_unique (split a) (linearDigit a) (monic_X.mul h₁) ⟨?_,?_⟩
  · have r0 := modByMonic_add_div a (monic_X (R:=R))
    have r1 := modByMonic_add_div (rotated a) h₁
    rw [modByMonic_X] at r0
    change rotated a %ₘ (X-C 1) + (X-C 1)*split a = rotated a at r1
    rw [modByMonic_X_sub_C_eq_C_eval] at r1
    calc
      _ = C (a.eval 0) + X*(C ((rotated a).eval 1) + (X-C 1)*split a) := by
        unfold linearDigit
        ring
      _ = _ := by rw [r1];exact r0
  · have bound : (linearDigit a).degree ≤ (1 : WithBot ℕ) := by
      calc
        _ ≤ max (C (a.eval 0)).degree (X*C ((rotated a).eval 1)).degree :=
          degree_add_le _ _
        _ ≤ 1 := by
          apply max_le
          · exact (degree_C_le).trans (by decide)
          · calc
              _ ≤ (X : R[X]).degree + (C ((rotated a).eval 1)).degree := degree_mul_le _ _
              _ ≤ 1 := by rw [degree_X]; simpa using (add_le_add_left (degree_C_le (a := (rotated a).eval 1)) (1 : WithBot ℕ))
    have h2 : ((X : R[X]) * (X-C 1)).degree = 2 := by
      rw [degree_eq_natDegree ((monic_X.mul h₁).ne_zero),
        monic_X.natDegree_mul h₁,natDegree_X,natDegree_X_sub_C]
      rfl
    rw [h2]
    exact bound.trans_lt (by decide)

omit [Nontrivial R] in
theorem rotated_coeff (a : R[X]) (n : ℕ) :
    (rotated a).coeff n = a.coeff (n+1) := by
  have t := coeff_divByMonic_X_sub_C_rec a (0:R) n
  simpa [rotated] using t

omit [Nontrivial R] in
theorem split_coeff (a : R[X]) (n : ℕ) :
    (split a).coeff n = ∑ k ∈ Finset.Icc (n+1) (rotated a).natDegree, a.coeff (k+1) := by
  rw [split, coeff_divByMonic_X_sub_C]
  simp only [one_pow,one_mul,rotated_coeff]

theorem digit_eval_affine (a : R[X]) (y : R) :
    (a %ₘ (X*(X-C 1))).eval y = a.eval 0 + y*(rotated a).eval 1 := by
  rw [(quotient_remainder a).2]
  rw [linearDigit,eval_add,eval_C,eval_mul,eval_X,eval_C]

omit [Nontrivial R] in
/-- A bounded suffix sum can use a fixed public degree cap instead of
discovering the polynomial's data-dependent exact degree. -/
theorem bounded_split_coeff (a : R[X]) (n B : ℕ) (bound : (rotated a).natDegree≤B) :
    (split a).coeff n = ∑ k ∈ Finset.Icc (n+1) B, a.coeff (k+1) := by
  rw [split_coeff]
  apply Finset.sum_subset
  · intro k hk
    have h := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans bound⟩
  · intro k hk no
    have h := Finset.mem_Icc.mp hk
    have above : (rotated a).natDegree < k :=
      Nat.lt_of_not_ge (fun hle => no (Finset.mem_Icc.mpr ⟨h.1,hle⟩))
    rw [← rotated_coeff]
    exact coeff_eq_zero_of_natDegree_lt above

#print axioms quotient_remainder
#print axioms rotated_coeff
#print axioms split_coeff
#print axioms digit_eval_affine
#print axioms bounded_split_coeff

def divided (a : R[X]) : ℕ → R[X]
  | 0 => a
  | j+1 => divided (split a) j

theorem digit_explicit (a : ℤ[X]) (j : ℕ) :
    digit a j = linearDigit (divided a j) := by
  induction j generalizing a with
  | zero =>
    exact (quotient_remainder a).2
  | succ j ih =>
    rw [digit, divided]
    change digit (a /ₘ (X*(X-C 1))) j = _
    rw [(quotient_remainder a).1]
    exact ih _

omit [Nontrivial R] in
theorem map_rotated {S : Type} [CommRing S] (f : R →+* S) (a : R[X]) :
    (rotated a).map f = rotated (a.map f) := by
  simp only [rotated,map_divByMonic f monic_X,Polynomial.map_X]

omit [Nontrivial R] in
theorem map_split {S : Type} [CommRing S] (f : R →+* S) (a : R[X]) :
    (split a).map f = split (a.map f) := by
  unfold split
  rw [map_divByMonic f (monic_X_sub_C (1:R)),map_rotated,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,map_one]

omit [Nontrivial R] in
theorem map_divided {S : Type} [CommRing S] (f : R →+* S) (a : R[X]) (j : ℕ) :
    (divided a j).map f = divided (a.map f) j := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => simp only [divided, ih, map_split]

omit [Nontrivial R] in
theorem eval_map_at {S : Type} [CommRing S] (f : R →+* S) (a : R[X]) (y : R) :
    (a.map f).eval (f y) = f (a.eval y) := by
  rw [Polynomial.eval_map,Polynomial.eval₂_at_apply]

theorem modular_producer (p d y j : ℕ) :
    TrackedTable.rowCoeff p d y j =
      let f := Int.castRingHom (Coeff p)
      let a := divided ((printed d).map f) j
      let z : Coeff p := y
      (a.eval 0 + z*(rotated a).eval 1) * (z*(z-1))^j := by
  let f := Int.castRingHom (Coeff p)
  let a := divided (printed d) j
  have eq : (digit (printed d) j).eval (y : ℤ) =
      a.eval 0 + (y : ℤ)*(rotated a).eval 1 := by
    rw [digit_explicit]
    change (linearDigit a).eval _ = _
    rw [← (quotient_remainder a).2,digit_eval_affine]
  change f ((digit (printed d) j).eval (y : ℤ) * (h.eval (y : ℤ))^j) = _
  rw [eq]
  have map0 : f (a.eval 0) = (a.map f).eval 0 := by
    rw [← eval_map_at f a 0,map_zero]
  have map1 : f ((rotated a).eval 1) = ((rotated a).map f).eval 1 := by
    rw [← eval_map_at f (rotated a) 1,map_one]
  have hd : a.map f = divided ((printed d).map f) j := map_divided f (printed d) j
  rw [map_mul,map_add,map_mul,map0,map1,map_rotated,map_pow,hd]
  simp [f,h]

#print axioms digit_explicit
#print axioms map_rotated
#print axioms map_split
#print axioms map_divided
#print axioms eval_map_at
#print axioms modular_producer

theorem inverse_explicit (d : ℕ) :
    inversePart d = ∑ j ∈ Finset.range (d+1),
      monomial j ((d+j).choose j : ℤ) := by
  ext n
  simp [inversePart_coeff,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial]

theorem printed_mod_explicit (p d : ℕ) :
    (printed d).map (Int.castRingHom (Coeff p)) =
      ((1: (Coeff p)[X])-X)^(d+1) *
        ∑ j ∈ Finset.range (d+1),
          monomial j ((d+j).choose j : Coeff p) := by
  rw [printed,inverse_explicit]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_X,Polynomial.map_sum,Polynomial.map_monomial,
    Int.coe_castRingHom,Int.cast_natCast]

open Paper7 CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files
/-- One fixed archive reader is used across every precision, jet size,
row bound and selected index. The common bank is in the actual source. -/
theorem uniform_lookup_machine :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : ℕ, ∀ (p d Y : ℕ) (y : Fin (Y+1)),
      let src := (TrackedTable.archiveQuery p d Y y).file
      ∃ t ≤ C*(src.length+1)^e, FileCall.Returns D o
        (Fields.word src) (Fields.word (TrackedTable.row p d y.val)) t t := by
  obtain ⟨D,o,C,e,run⟩ := NativeDfsControl.Archive.lookup.returns
  refine ⟨D,o,C,e,?_⟩
  intro p d Y y
  simpa only [TrackedTable.lookup_answer] using run (TrackedTable.archiveQuery p d Y y)

#print axioms inverse_explicit
#print axioms printed_mod_explicit
#print axioms uniform_lookup_machine

/-- Register residues are p-bit; only bounded-width temporaries are needed
before immediate modular reduction. -/
theorem packed_temporaries (p : ℕ) (x y : Coeff p) :
    x.val+y.val < 2^(p+1) ∧
    x.val+(2^p-y.val) < 2^(p+1) ∧ x.val*y.val < 2^(2*p) := by
  constructor
  · rw [pow_succ]
    have bx := x.val_lt
    have by_ := y.val_lt
    omega
  constructor
  · rw [pow_succ]
    have bx := x.val_lt
    omega
  · rw [two_mul,pow_add]
    apply (Nat.mul_le_mul_right y.val x.val_lt.le).trans_lt
    exact Nat.mul_lt_mul_of_pos_left y.val_lt (by positivity)

#print axioms packed_temporaries

end SharpETH.Compact.TrackGenerator