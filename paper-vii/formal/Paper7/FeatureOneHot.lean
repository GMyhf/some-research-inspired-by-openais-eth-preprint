import Paper7.FeatureRoutedMap

/-! An arbitrary finite-state numerical primitive supplies its genuine
routing table by executing that primitive on the two decoded states. The
shared raw program and its final public scalar decoder are compiled. -/

namespace Paper7.FeatureOneHot

open SharedCircuit TreeDescent FeatureMoments FeatureTables FiniteArithmetic FeatureProgram FeatureContexts
open scoped BigOperators

variable {B A R : Type} [DecidableEq B] [Fintype A] [CommSemiring R]

inductive Gate (B A : Type) (n : ℕ) where
  | constant (a : A)
  | input (i : B) (v : Bool → A)
  | binary (a b : Fin n) (h : A → A → A)

def Gate.value (x : B → Bool) {n : ℕ} (g : Gate B A n) (old : Fin n → A) : A :=
  match g with
  | .constant a => a
  | .input i v => v (x i)
  | .binary a b h => h (old a) (old b)

noncomputable def featureGate {n : ℕ} : Gate B A n → FeatureProgram.Gate B R (Fintype.card A) n
  | .constant a => .constant (indicator a)
  | .input i v => .input i (fun b => indicator (v b))
  | .binary a b h => .bilinear a b (binaryTable h)

noncomputable def feature {n : ℕ} (p : Program (Gate B A) n) :
    Program (FeatureProgram.Gate B R (Fintype.card A)) n := translate featureGate p

noncomputable def gateData {n : ℕ} (g : Gate B A n) : FeatureRoutedCompiler.GateData (featureGate (R:=R) g) :=
  match g with
  | .constant _ | .input _ _ => ()
  | .binary _ _ h =>
    ⟨fun kl => Fintype.equivFin A (h ((Fintype.equivFin A).symm kl.1) ((Fintype.equivFin A).symm kl.2)),
      fun _ _ _ => rfl⟩

noncomputable def data : {n : ℕ} → (p : Program (Gate B A) n) → FeatureRoutedCompiler.Data (feature (R:=R) p)
  | _, .empty => ()
  | _, .push p g => ⟨data p,gateData g⟩

omit [DecidableEq B] in
theorem feature_values {n : ℕ} (p : Program (Gate B A) n) (x : B → Bool) :
    values (feature (R:=R) p) x=fun i => indicator (p.run (Gate.value x) i) := by
  apply translated_values Gate.value featureGate indicator
  intro x n g old
  funext j
  cases g with
  | constant a => rfl
  | input i v => rfl
  | binary a b h => exact indicator_transition h (old a) (old b) j

noncomputable def decodeProgram {n : ℕ} (p : Program (Gate B A) n) (out : Fin n) (decode : A → R) :
    Program (FeatureProgram.Gate B R (Fintype.card A)) (n+1) :=
  .push (feature p) (.affine out out (fun _ => 0)
    (fun _ k => decode ((Fintype.equivFin A).symm k)) (fun _ _ => 0))

noncomputable def decodeData {n : ℕ} (p : Program (Gate B A) n) (out : Fin n) (decode : A → R) :
    FeatureRoutedCompiler.Data (decodeProgram p out decode) := ⟨data p,()⟩

omit [DecidableEq B] in
theorem decoded_value {n : ℕ} (p : Program (Gate B A) n) (out : Fin n) (decode : A → R)
    (x : B → Bool) (j : Fin (Fintype.card A)) :
    values (decodeProgram p out decode) x 0 j=decode (p.run (Gate.value x) out) := by
  change 0+(∑ k, decode ((Fintype.equivFin A).symm k)*values (feature p) x out k)+
    (∑ _k : Fin (Fintype.card A), (0:R)*values (feature p) x out _k)=_
  rw [feature_values]
  simp [indicator,mul_ite]

variable [Fintype B]

noncomputable def weighted {n : ℕ} (p : Program (Gate B A) n) (out : Fin n) (decode : A → R)
    (j : Fin (Fintype.card A)) : Circuit R (B × Bool) Unit :=
  FeatureRoutedCompiler.weighted (decodeProgram p out decode) (decodeData p out decode) 0 j

theorem weighted_cost {n : ℕ} (p : Program (Gate B A) n) (out : Fin n) (decode : A → R)
    (j : Fin (Fintype.card A)) :
    (weighted p out decode j).gates≤16*(n+2)*(Fintype.card B+1)*(Fintype.card A+1)^2*
      2^(width (erase (decodeProgram p out decode))) :=
  FeatureRoutedCompiler.weighted_cost (decodeProgram p out decode) (decodeData p out decode) 0 j

theorem weighted_correct {n : ℕ} (p : Program (Gate B A) n) (out : Fin n) (decode : A → R)
    (j : Fin (Fintype.card A)) (U : B × Bool → R) :
    evaluate (weighted p out decode j) U ()=
      ∑ x : B → Bool, (∏ i, U (i,x i))*decode (p.run (Gate.value x) out) := by
  rw [weighted,FeatureRoutedCompiler.weighted_correct]
  simp_rw [decoded_value]

theorem formal_weighted {n : ℕ} (p : Program (Gate B A) n) (out : Fin n) (decode : A → R)
    (j : Fin (Fintype.card A)) :
    evaluate (circuitMap (MvPolynomial.C : R →+* MvPolynomial (B × Bool) R) (weighted p out decode j))
        MvPolynomial.X ()=
      ∑ x : B → Bool, (∏ i, MvPolynomial.X (i,x i))*MvPolynomial.C (decode (p.run (Gate.value x) out)) := by
  rw [weighted,FeatureRoutedCompiler.formal_weighted]
  simp_rw [decoded_value]

/-- No nonemptiness assumption on the finite state alphabet is hidden:
the actual source output on the all-false input supplies an index. -/
theorem finite_state_compiler {n : ℕ} (p : Program (Gate B A) n) (out : Fin n) (decode : A → R) :
    ∃ c : Circuit R (B × Bool) Unit,
      c.gates≤16*(n+2)*(Fintype.card B+1)*(Fintype.card A+1)^2*
        2^(width (erase (decodeProgram p out decode))) ∧
      evaluate (circuitMap (MvPolynomial.C : R →+* MvPolynomial (B × Bool) R) c)
          MvPolynomial.X ()=
        ∑ x : B → Bool, (∏ i, MvPolynomial.X (i,x i))*MvPolynomial.C (decode (p.run (Gate.value x) out)) := by
  let j := Fintype.equivFin A (p.run (Gate.value (fun _ => false)) out)
  exact ⟨weighted p out decode j,weighted_cost p out decode j,formal_weighted p out decode j⟩

#print axioms feature_values
#print axioms decoded_value
#print axioms weighted_cost
#print axioms weighted_correct
#print axioms formal_weighted
#print axioms finite_state_compiler

end Paper7.FeatureOneHot
