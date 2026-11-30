import Paper7.BooleanMultilinear

/-! An adaptive, exact identification protocol must inspect every Boolean
point even when its only promised inputs are multiaffine polynomials. -/

namespace Paper7.BooleanQuery

open MvPolynomial BooleanSection
open scoped Classical

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

inductive Protocol (I R : Type*) [CommRing R] where
  | halt (P : MvPolynomial I R)
  | ask (point : I → Bool) (next : R → Protocol I R)

def run : Protocol I R → MvPolynomial I R → MvPolynomial I R
  | .halt P, _ => P
  | .ask x next, P => run (next (eval (fun i => bitValue (x i)) P)) P

noncomputable def points : Protocol I R → MvPolynomial I R → Finset (I → Bool)
  | .halt _, _ => ∅
  | .ask x next, P => insert x (points (next (eval (fun i => bitValue (x i)) P)) P)

def calls : Protocol I R → MvPolynomial I R → ℕ
  | .halt _, _ => 0
  | .ask x next, P => 1+calls (next (eval (fun i => bitValue (x i)) P)) P

omit [DecidableEq I] in
theorem locality (t : Protocol I R) (P Q : MvPolynomial I R)
    (h : ∀ u∈points t P, eval (fun i => bitValue (u i)) P=eval (fun i => bitValue (u i)) Q) :
    run t P=run t Q := by
  induction t with
  | halt A => rfl
  | ask u next ih =>
    have hu := h u (Finset.mem_insert_self ..)
    simp only [run]
    rw [← hu]
    apply ih
    intro v hv
    exact h v (Finset.mem_insert_of_mem hv)

omit [DecidableEq I] in
theorem points_le_calls (t : Protocol I R) (P : MvPolynomial I R) :
    (points t P).card≤calls t P := by
  induction t with
  | halt A => simp [points,calls]
  | ask u next ih =>
    have hh := Finset.card_insert_le u (points (next (eval (fun i => bitValue (u i)) P)) P)
    have hi := ih (eval (fun i => bitValue (u i)) P)
    dsimp [points,calls]
    omega

theorem every_point [Nontrivial R] (t : Protocol I R)
    (h : ∀ P : MvPolynomial I R, (∀ i, P.degreeOf i≤1) → run t P=P) :
    points t 0=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro u
  by_contra hu
  obtain ⟨hne,hdeg,hvan⟩ := BooleanMultilinear.unqueried_indicator (R:=R) (points t 0) u hu
  have hh : run t 0=run t (selector u) := locality t 0 (selector u) (by
    intro v hv
    rw [map_zero,hvan v hv])
  rw [h 0 (by intro i; simp),h (selector u) hdeg] at hh
  exact hne hh.symm

theorem lower_bound [Nontrivial R] (t : Protocol I R)
    (h : ∀ P : MvPolynomial I R, (∀ i, P.degreeOf i≤1) → run t P=P) :
    2^Fintype.card I≤calls t 0 := by
  have hh := points_le_calls t 0
  rw [every_point t h,Finset.card_univ,Fintype.card_fun,Fintype.card_bool] at hh
  exact hh

#print axioms locality
#print axioms every_point
#print axioms lower_bound

end Paper7.BooleanQuery
