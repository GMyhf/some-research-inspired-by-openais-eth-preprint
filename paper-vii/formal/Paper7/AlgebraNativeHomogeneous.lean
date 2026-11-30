import Paper7.AlgebraNativeApproximation
import Paper7.HomogeneousCompilation

/-! Extraction of the single-degree N7 limit by an ordinary circuit with
only variable inputs and scalar constants. -/

namespace Paper7.NativeTopology

open MvPolynomial BalancedFactors SharedCircuit TreeDescent

variable {K : Type} [Field K] {m n : ℕ}

private def rawGate {k : ℕ} (g : ArithGate (Bare m K) K k) : ArithGate (Fin m) K k := match g with
  | .input (.inl i) => .input i
  | .input (.inr c) => .constant c
  | .constant c => .constant c
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j
  | .oneMinus i => .oneMinus i

private def raw : {n : ℕ} → SLP (Bare m K) K n → SLP (Fin m) K n
  | _,.empty => .empty
  | _,.push p g => (raw p).push (rawGate g)

private theorem raw_values {n : ℕ} (p : SLP (Bare m K) K n) :
    (raw p).formal.values X = BalancedFactors.values p (Sum.elim X C) := by
  induction p with
  | empty => exact funext fun i => i.elim0
  | @push k p g ih =>
    funext i
    cases i using Fin.cases with
    | succ i => exact congrFun ih i
    | zero =>
      change ArithGate.interpret X ((rawGate g).mapConstants C) ((raw p).formal.values X)=
        ArithGate.interpret (Sum.elim X C) (g.mapConstants C) (BalancedFactors.values p _)
      rw [ih]
      cases g with
      | input j => cases j <;> rfl
      | constant | add | sub | mul | oneMinus => rfl

theorem bare_homogenize (P : Program (Node (Bare m K)) n) (out : Ref (Bare m K) n) (d : ℕ) :
    ∃c : Circuit K (Fin m) Unit,c.gates≤2*(3*n+1)*(d+1)^2 ∧
      c.evalMap C X ()=homogeneousComponent d (bareOutput P out) := by
  let z := BalancedFactors.compile (K:=K) P
  let gate : ArithGate (Bare m K) K z.size := match out with | .leaf a => .input a | .gate _ => .constant 0
  let prog := z.slp.push gate
  let i : Fin (z.size+1) := match out with | .leaf _ => 0 | .gate j => (z.keep j).succ
  let c := HomogeneousCompilation.extract d (raw prog) i
  refine ⟨c,?_,?_⟩
  · have h := HomogeneousCompilation.extract_cost d (raw prog) i
    simpa [z,compile_size] using h
  · rw [show c=HomogeneousCompilation.extract d (raw prog) i from rfl,HomogeneousCompilation.extract_polynomial,raw_values]
    congr 1
    cases out with
    | leaf a => rfl
    | gate j => exact compile_value P (Sum.elim X C) j

theorem exact_component (m T B d : ℕ) (Z : MvPolynomial (Fin m) ℚ)
    (supply : Approximates m T B (Subtype.val : Exponents (Fin m) d → _) (fun u => coeff u.val Z)) :
    ∃c : Circuit ℂ (Fin m) Unit,c.gates≤2*(3*T+1)*(d+1)^2 ∧
      c.evalMap C X ()=homogeneousComponent d (map (algebraMap ℚ ℂ) Z) := by
  obtain ⟨n,hn,P,out,h⟩ := exact_coordinates _ _ _ _ _ supply
  obtain ⟨c,hc,he⟩ := bare_homogenize P out d
  refine ⟨c,hc.trans (by gcongr),he.trans ?_⟩
  ext u
  simp only [coeff_homogeneousComponent,coeff_map]
  split_ifs with hu
  · exact h ⟨u,hu⟩
  · rfl

#print axioms bare_homogenize
#print axioms exact_component

end Paper7.NativeTopology
