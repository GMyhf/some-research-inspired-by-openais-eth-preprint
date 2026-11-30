import Paper7.FinitePrecisionAffinePair
import Paper7.ScalarExtensionCompilation

/-! A circuit over any oversize residue field, with one joint
coefficient-convolution pass and a shared binary geometric sum. -/

namespace Paper7.RadixGrid

open SharedCircuit ArithmeticCompilation HomogeneousCompilation TreeDescent MvPolynomial DegreeComponent
open scoped BigOperators

variable {I : Type} {F E : Type*} [Field F] [Field E]

private def twoInputs (F : Type*) : Program (ArithGate Bool F) 2 :=
  .push (.push .empty (.input false)) (.input true)

private def geoResult (c : F) (d : ℕ) :=
  DivisionElimination.componentCircuit (fun (_ : Bool) => 0) (twoInputs F) 1 0 c d

def pairGeometric (c : F) (d : ℕ) : Circuit F Bool Unit :=
  lowerProgram (geoResult c d).body (geoResult c d).port

theorem pairGeometric_cost (c : F) (d : ℕ) :
    (pairGeometric c d).gates ≤ 26+10*(d+1).size := by
  have h := lowerProgram_cost (geoResult c d).body (geoResult c d).port
  have h' : (geoResult c d).length ≤ 3*2+7+5*(d+1).size :=
    DivisionElimination.component_cost _ _ _ _ _ _
  change (lowerProgram _ _).gates ≤ _
  omega

theorem pairGeometric_values {S : Type*} [CommRing S] (f : F→+*S) (x : Bool→S) (c : F) (d : ℕ) :
    (pairGeometric c d).evalMap f x () =
      f c*x false*∑ j∈Finset.range (d+1),(1-f c*x true)^j := by
  rw [pairGeometric,lowerProgram_values,← formal_eval₂]
  have he := DivisionElimination.component_polynomial (fun (_: Bool) => (0:F)) (twoInputs F) 1 0 c d
  change (geoResult c d).body.formal.values X (geoResult c d).port =
    C c*translate (fun _=>0) (X false)*∑ j∈Finset.range (d+1),(1-C c*translate (fun _=>0) (X true))^j at he
  rw [he]
  simp [translate]

def geometricPairProgram (a : I→F) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (d s : ℕ) (c : F) : Circuit F I Unit :=
  .seq (translatedCoefficients a p (d+s))
    (.seq (.wiring fun b => if b then .inl (v,⟨s,by omega⟩) else .inl (u,⟨d+s,by omega⟩))
      (pairGeometric c d))

theorem geometricPair_cost (a : I→F) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (d s : ℕ) (c : F) :
    (geometricPairProgram a p u v d s c).gates ≤ 10*n*(d+s+1)^2+26+10*(d+1).size := by
  simp only [geometricPairProgram,Circuit.gates,zero_add]
  have hc := translatedCoefficients_cost a p (d+s)
  have hg := pairGeometric_cost c d
  omega

theorem geometricPair_component (a : I→F) {n : ℕ} (p : Program (ArithGate I F) n) (u v : Fin n)
    (d s : ℕ) (H : MvPolynomial I F) (hH : H.IsHomogeneous d)
    (hAB : homogeneousComponent (d+s) (p.formal.values X u)=H*homogeneousComponent s (p.formal.values X v))
    (ha : eval a (homogeneousComponent s (p.formal.values X v))≠0) :
    let c := (eval a (homogeneousComponent s (p.formal.values X v)))⁻¹
    homogeneousComponent d ((geometricPairProgram a p u v d s c).evalMap C X ())=H := by
  dsimp only
  let c := (eval a (homogeneousComponent s (p.formal.values X v)))⁻¹
  let z (b : Bool) : MvPolynomial I F := if b then
    (translatedCoefficients a p (d+s)).evalMap C X (v,⟨s,by omega⟩) else
    (translatedCoefficients a p (d+s)).evalMap C X (u,⟨d+s,by omega⟩)
  have he : (geometricPairProgram a p u v d s c).evalMap C X ()=(pairGeometric c d).evalMap C z () := by
    change (pairGeometric c d).evalMap C _ ()=_
    congr 1
    funext b;cases b <;> rfl
  rw [he,pairGeometric_values]
  simp only [z,Bool.false_eq_true,↓reduceIte,translatedCoefficients_correct]
  exact geometric_component _ _ H a d hH hAB ha

theorem map_component (f : F→+*E) (d : ℕ) (P : MvPolynomial I F) :
    MvPolynomial.map f (homogeneousComponent d P)=homogeneousComponent d (MvPolynomial.map f P) := by
  classical
  ext α
  simp only [coeff_map,coeff_homogeneousComponent]
  split_ifs <;> simp

theorem gradedPair_extension [Finite I] [Fintype E] (f : F→+*E) {n : ℕ} (p : Program (ArithGate I F) n)
    (u v : Fin n) (d s : ℕ) (H : MvPolynomial I F) (hH : H.IsHomogeneous d)
    (hAB : homogeneousComponent (d+s) (p.formal.values X u)=H*homogeneousComponent s (p.formal.values X v))
    (hB : homogeneousComponent s (p.formal.values X v)≠0) (hsize : s<Fintype.card E) :
    ∃ Q : Circuit E I Unit, Q.gates≤10*n*(d+s+1)^2+26+10*(d+1).size ∧
      homogeneousComponent d (Q.evalMap C X ())=MvPolynomial.map f H := by
  classical
  let B := homogeneousComponent s ((p.mapConstants f).formal.values X v)
  have hne : B≠0 := by
    dsimp [B];rw [ScalarExtensionCompilation.formal_map,←map_component]
    exact fun hz => hB ((MvPolynomial.map_injective f f.injective) (hz.trans (map_zero _).symm))
  have ha : ∃ a : I→E, eval a B≠0 := by
    by_contra! han
    apply hne
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _=>Finset.univ)
    · intro i
      exact (degreeOf_le_totalDegree B i).trans_lt (by
        simpa [B,(homogeneousComponent_isHomogeneous _ _).totalDegree hne] using hsize)
    · exact fun x _ => han x
  obtain ⟨a,ha⟩ := ha
  refine ⟨_,geometricPair_cost a (p.mapConstants f) u v d s (eval a B)⁻¹,?_⟩
  apply geometricPair_component a (p.mapConstants f) u v d s _ (hH.map f) _ ha
  simpa only [ScalarExtensionCompilation.formal_map,←map_component,map_mul] using congrArg (MvPolynomial.map f) hAB

#print axioms geometricPair_component
#print axioms gradedPair_extension

end Paper7.RadixGrid
