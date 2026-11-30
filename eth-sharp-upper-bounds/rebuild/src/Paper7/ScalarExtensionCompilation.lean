import Paper7.ExactDivisionElimination
import Mathlib.RingTheory.Localization.FractionRing

namespace Paper7.ScalarExtensionCompilation

open SharedCircuit ArithmeticCompilation DivisionElimination MvPolynomial

variable {I R S U : Type*}

theorem mapConstants_comp (f : R → S) (g : S → U) {n : ℕ}
    (p : Program (ArithGate I R) n) :
    (p.mapConstants f).mapConstants g = p.mapConstants (g ∘ f) := by
  induction p with
  | empty => rfl
  | push p op ih =>
    change Program.push ((p.mapConstants f).mapConstants g)
      ((op.mapConstants f).mapConstants g) = _
    rw [ih]
    congr 1
    cases op <;> rfl

theorem formal_map [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (p : Program (ArithGate I R) n) (i : Fin n) :
    (p.mapConstants f).formal.values X i = map f (p.formal.values X i) := by
  change ((p.mapConstants f).mapConstants C).values X i =
    eval₂Hom (C.comp f) X (p.formal.values X i)
  rw [mapConstants_comp,formal_eval₂]
  rfl

variable {F E : Type*} [Field F] [Field E] [Infinite E]

/-- A field extension transports the original charged numerator/denominator
program with the same topology. No successful input over the base field is
required when the extension is infinite. -/
theorem extension_component (f : F →+* E) (t : RationalCircuit.Trace I F)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hformal : t.num = H*t.den) (hden : t.den ≠ 0) :
    ∃ Q : Output I E, Q.length ≤ 12*t.length+10+5*(d+1).size ∧
      homogeneousComponent d (Q.body.formal.values X Q.port) = map f H := by
  classical
  let p := (RationalCircuit.compile t.program).body
  let u := (RationalCircuit.compile t.program).numerator t.output
  let v := (RationalCircuit.compile t.program).denominator t.output
  have hnon : map f t.den ≠ 0 := by
    intro hz
    apply hden
    exact (map_injective f f.injective) (by simpa using hz)
  have hpoint : ∃ a : I → E, eval a (map f t.den) ≠ 0 := by
    by_contra! hh
    exact hnon (MvPolynomial.funext fun x => by simp [hh x])
  obtain ⟨a,ha⟩ := hpoint
  have hAB : (p.mapConstants f).formal.values X u = map f H*(p.mapConstants f).formal.values X v := by
    rw [formal_map,formal_map]
    exact (congrArg (map f) hformal).trans (map_mul _ _ _)
  have hB : eval a ((p.mapConstants f).formal.values X v) ≠ 0 := by
    rw [formal_map]
    exact ha
  obtain ⟨Q,hQ,hout⟩ := component_correct a (p.mapConstants f) u v (map f H) d (hH.map f) hAB hB
  have hc := RationalCircuit.cleared_cost t.program
  exact ⟨Q,by omega,hout⟩

abbrev InfiniteField (F : Type*) [Field F] := FractionRing (Polynomial F)

noncomputable instance infiniteFieldInfinite (F : Type*) [Field F] : Infinite (InfiniteField F) :=
  Infinite.of_injective (algebraMap (Polynomial F) (InfiniteField F))
    (IsFractionRing.injective (Polynomial F) (InfiniteField F))

/-- A concrete infinite extension works for every field, including finite
fields. Its scalar homomorphism is the constant-polynomial embedding into
the fraction field of the polynomial ring. -/
theorem concrete_extension_component (t : RationalCircuit.Trace I F)
    (H : MvPolynomial I F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hformal : t.num = H*t.den) (hden : t.den ≠ 0) :
    ∃ Q : Output I (InfiniteField F), Q.length ≤ 12*t.length+10+5*(d+1).size ∧
      homogeneousComponent d (Q.body.formal.values X Q.port) =
        map ((algebraMap (Polynomial F) (InfiniteField F)).comp Polynomial.C) H := by
  exact extension_component _ t H d hH hformal hden

theorem extension_exact {J : Type} (f : F →+* E) (t : RationalCircuit.Trace J F)
    (H : MvPolynomial J F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hformal : t.num = H*t.den) (hden : t.den ≠ 0) :
    ∃ c : TreeDescent.Circuit E J Unit,
      c.gates ≤ (64*t.length+50)*(d+1)^2 ∧ c.evalMap C X ()=map f H := by
  by_cases hz : H=0
  · refine ⟨.wiring (fun _ => .inr 0),by simp [TreeDescent.Circuit.gates],?_⟩
    simp [TreeDescent.Circuit.evalMap,TreeDescent.Wire.evalMap,hz]
  · have hd := CircuitDegree.target_degree (RationalCircuit.compile t.program).body
      ((RationalCircuit.compile t.program).numerator t.output)
      ((RationalCircuit.compile t.program).denominator t.output) H d hH hz hden hformal
    have hsize := CircuitDegree.binary_size_bound _ d hd
    have hclear := RationalCircuit.cleared_cost t.program
    obtain ⟨Q,hQ,hout⟩ := extension_component f t H d hH hformal hden
    have hb : Q.length≤32*t.length+25 := by omega
    refine ⟨HomogeneousCompilation.extract d Q.body Q.port,?_,?_⟩
    · calc
        _ ≤ 2*Q.length*(d+1)^2 := HomogeneousCompilation.extract_cost _ _ _
        _ ≤ 2*(32*t.length+25)*(d+1)^2 := by gcongr
        _ = _ := by ring
    · rw [HomogeneousCompilation.extract_polynomial,hout]

theorem concrete_extension_exact {J : Type} (t : RationalCircuit.Trace J F)
    (H : MvPolynomial J F) (d : ℕ) (hH : H.IsHomogeneous d)
    (hformal : t.num = H*t.den) (hden : t.den ≠ 0) :
    ∃ c : TreeDescent.Circuit (InfiniteField F) J Unit,
      c.gates ≤ (64*t.length+50)*(d+1)^2 ∧
      c.evalMap C X ()=map ((algebraMap (Polynomial F) (InfiniteField F)).comp Polynomial.C) H := by
  exact extension_exact _ t H d hH hformal hden

#print axioms formal_map
#print axioms extension_component
#print axioms concrete_extension_component
#print axioms extension_exact
#print axioms concrete_extension_exact

end Paper7.ScalarExtensionCompilation
