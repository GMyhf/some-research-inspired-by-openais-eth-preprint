import Paper7.AlgebraNativeSignClauses
import Paper7.AlgebraNativeScalarWord
import Paper7.AlgebraNativePolynomialWidths

/-! The frozen ordinary clause program starts at the explicit sign
bits and returns the exact model count in its constant U,V coordinate.
Every internal quotient is justified, on every Boolean input. -/

namespace Paper7.NativeSigns

open NativeNetwork NativeOrder NativeShadow NativePrograms NativeFinite DefinitionalCNF
  TruncatedProbeMenu Polynomial
open scoped Polynomial Classical

variable {V : Type} [Fintype V] (F : CNF V)
  {f : Base[X]} (hf : f.Monic) (hd : 0<f.natDegree) {ell H : ℕ} (hl : 0<ell)
  (T : Run (source hf hd ell (CNFCloning.Position F)) H (Fintype.card V)
    (net (A:=Coeff f ell) F))

theorem count_fits (s : FixedClause.Signs F) :
    Fintype.card {z : V→Bool // Holds (FixedClause.repaint F s) z}<2^(Fintype.card V+1) := by
  have bound := Fintype.card_le_of_injective
    (Subtype.val : {z : V→Bool // Holds (FixedClause.repaint F s) z}→(V→Bool)) Subtype.val_injective
  have power : 2^(Fintype.card V)<2^(Fintype.card V+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have bound' : Fintype.card {z : V→Bool // Holds (FixedClause.repaint F s) z} ≤ 2^(Fintype.card V) := by
    simpa using bound
  exact bound'.trans_lt power

theorem sign_program :
    Coordinates (twoBasis hf hd ell) (raw F) (List.replicate T.quotientDepth T.poleMax)
      (Fintype.card V+1) (fun s=>explicitWords hf hd (raw F) T s (Fintype.card V+1)) :=
  explicit_program hf hd (raw F) T

theorem sign_legal (s : FixedClause.Signs F) :
    Run.inputLegal (twoBasis hf hd ell) (numericOrder hf hd ell)
      (MvPolynomial.eval (fun i=>(raw F i s : Coeff f ell))) T (Fintype.card V+1) :=
  explicit_legal hf hd (raw F) T s

theorem sign_count (s : FixedClause.Signs F) :
    (coord (twoBasis hf hd ell) (Fintype.card V+1)
      (explicitWords hf hd (raw F) T s (Fintype.card V+1)) (⟨0,hd⟩,⟨0,hl⟩)).val=
      Fintype.card {z : V→Bool // Holds (FixedClause.repaint F s) z} := by
  rw [explicit_correct,actual_count]
  exact scalar_exact hf hd hl _ _ (count_fits F s)

theorem count_program :
    PrivateProgram (raw F) (List.replicate T.quotientDepth T.poleMax) (Fintype.card V+1)
      (fun s=>coord (twoBasis hf hd ell) (Fintype.card V+1)
        (explicitWords hf hd (raw F) T s (Fintype.card V+1)) (⟨0,hd⟩,⟨0,hl⟩)) :=
  sign_program F hf hd T (⟨0,hd⟩,⟨0,hl⟩)

omit [Fintype V] in
theorem bit_inputs (s : FixedClause.Signs F) (i : CNFCloning.Position F) :
    raw F i s=0 ∨ raw F i s=1 := by
  cases h : s i <;> simp [raw,h]

#print axioms sign_program
#print axioms sign_legal
#print axioms sign_count
#print axioms count_program

end Paper7.NativeSigns
