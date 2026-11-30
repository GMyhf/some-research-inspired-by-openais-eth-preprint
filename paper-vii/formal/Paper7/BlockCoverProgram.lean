import Paper7.ScaledPinsSharp

/-! An actual linear-size certificate-bearing DAG for the sharp scale
counterexample.  The output remains at register zero after each append. -/

namespace Paper7.BlockCover

open scoped BigOperators
open MvPolynomial SharedCircuit

variable {B : Type} {R : Type*} [DecidableEq B] [CommRing R]

structure ProductProgram (B R : Type*) where
  extra : ℕ
  body : Program (ArithGate (Vars B) R) (extra+1)

def ProductProgram.variable (p : ProductProgram B R) (ib : Vars B) : ProductProgram B R where
  extra := p.extra+2
  body := .push (.push p.body (.input ib)) (.mul 0 1)

def ProductProgram.linear (p : ProductProgram B R) (ib : Vars B) (r : R) : ProductProgram B R where
  extra := p.extra+4
  body := .push (.push (.push (.push p.body (.input ib)) (.constant r)) (.sub 1 0)) (.mul 0 3)

def buildVariables (z : B → Bool) : List B → ProductProgram B R
  | [] => ⟨0,.push .empty (.constant 1)⟩
  | i::L => (buildVariables z L).variable (i,z i)

def linears (ib : Vars B) : List R → ProductProgram B R → ProductProgram B R
  | [],p => p
  | r::L,p => linears ib L (p.linear ib r)

omit [DecidableEq B] in
theorem buildVariables_size (z : B → Bool) (L : List B) :
    (buildVariables (R := R) z L).extra = 2*L.length := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [buildVariables,ProductProgram.variable,List.length_cons,ih]; omega

omit [DecidableEq B] [CommRing R] in
theorem linears_size (ib : Vars B) (L : List R) (p : ProductProgram B R) :
    (linears ib L p).extra = p.extra+4*L.length := by
  induction L generalizing p with
  | nil => simp [linears]
  | cons r L ih => simp [linears,ih,ProductProgram.linear,List.length_cons]; omega

omit [CommRing R] in
theorem variable_label (p : ProductProgram B R) (ib : Vars B) :
    labels (p.variable ib).body 0 = {ib.1} ∪ labels p.body 0 := rfl

omit [CommRing R] in
theorem linear_label (p : ProductProgram B R) (ib : Vars B) (r : R) :
    labels (p.linear ib r).body 0 = labels p.body 0 := by
  change ({ib.1} ∩ ∅) ∪ labels p.body 0 = _
  simp

theorem buildVariables_label (z : B → Bool) (L : List B) :
    labels (buildVariables (R := R) z L).body 0 = L.toFinset := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [buildVariables,variable_label,ih]; simp

omit [CommRing R] in
theorem linears_label (ib : Vars B) (L : List R) (p : ProductProgram B R) :
    labels (linears ib L p).body 0 = labels p.body 0 := by
  induction L generalizing p with
  | nil => rfl
  | cons r L ih => rw [linears,ih,linear_label]

omit [DecidableEq B] in
theorem buildVariables_polynomial (z : B → Bool) (L : List B) :
    (buildVariables (R := R) z L).body.formal.values X 0 = (L.map (fun i => X (i,z i))).prod := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change X (i,z i)*(buildVariables z L).body.formal.values X 0 = _
    rw [ih,List.map_cons,List.prod_cons]

omit [DecidableEq B] in
theorem linears_polynomial (ib : Vars B) (L : List R) (p : ProductProgram B R) :
    (linears ib L p).body.formal.values X 0 =
      p.body.formal.values X 0 * (L.map (fun r => X ib-C r)).prod := by
  induction L generalizing p with
  | nil => simp [linears]
  | cons r L ih =>
    rw [linears,ih,List.map_cons,List.prod_cons]
    change ((X ib-C r)*p.body.formal.values X 0)*_ = _
    ring

variable [Fintype B]

noncomputable def sharpProgram (z : B → Bool) (i : B) (S : Finset R) : ProductProgram B R :=
  linears (i,z i) S.toList (buildVariables z (Finset.univ.toList))

omit [DecidableEq B] in
theorem sharpProgram_size (z : B → Bool) (i : B) (S : Finset R) :
    (sharpProgram z i S).extra+1 = 2*Fintype.card B+4*S.card+1 := by
  simp [sharpProgram,linears_size,buildVariables_size]

theorem sharpProgram_label (z : B → Bool) (i : B) (S : Finset R) :
    labels (sharpProgram z i S).body 0=Finset.univ := by
  simp [sharpProgram,linears_label,buildVariables_label]

variable {F : Type*} [Field F]

omit [DecidableEq B] in
theorem sharpProgram_polynomial (z : B → Bool) (i : B) (S : Finset F) :
    (sharpProgram z i S).body.formal.values X 0=sharpPolynomial z i S := by
  classical
  rw [sharpProgram,linears_polynomial,buildVariables_polynomial,sharpPolynomial,monomial_exponent]
  simp

theorem sharpProgram_counterexample (z : B → Bool) (i : B) (S : Finset F)
    (hS : ∀ t∈S, t≠0) :
    let p := sharpProgram z i S
    p.extra+1=2*Fintype.card B+4*S.card+1 ∧
    labels p.body 0=Finset.univ ∧
    (p.body.formal.values X 0).totalDegree ≤ Fintype.card B+S.card ∧
    (∀ w t, t∈S → p.body.values (fun ib => t*pin w ib) 0=0) ∧
    homogeneousComponent (Fintype.card B) (p.body.formal.values X 0)≠0 := by
  dsimp only
  refine ⟨sharpProgram_size z i S,sharpProgram_label z i S,?_,?_,?_⟩
  · rw [sharpProgram_polynomial]; exact sharp_degree z i S
  · intro w t ht
    rw [← formal_output,sharpProgram_polynomial]
    exact sharp_samples_zero z i S w t ht
  · rw [sharpProgram_polynomial]
    exact sharp_component_nonzero z i S hS

#print axioms sharpProgram_size
#print axioms sharpProgram_label
#print axioms sharpProgram_polynomial
#print axioms sharpProgram_counterexample

end Paper7.BlockCover
