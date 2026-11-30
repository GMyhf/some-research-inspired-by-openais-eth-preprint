import Paper7.AlgebraNativeInputPrograms

/-! Original polynomial entries evaluated from their explicit integer
input wires; the monic extension and jet coefficients are unchanged.
This is a program on numerical inputs, with no bound claimed on the
degree or size of a characteristic-zero polynomial representation. -/

namespace Paper7.NativePrograms

open TruncatedProbeMenu NativeNetwork MvPolynomial

variable {A J X I : Type} [CommRing A] [Algebra Base A] [Fintype J]
  (b : Module.Basis J Base A) (raw : I→X→ℤ)

theorem polynomial (P : MvPolynomial I A) (w : ℕ) :
    Coordinates b raw [] w (fun x=>NativeWords.reduce A w (eval (fun i=>(raw i x : A)) P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using constant b raw [] w (NativeWords.reduce A w a)
  | add P Q hp hq =>
    simpa only [map_add] using add b raw hp hq
  | mul_X P i hp =>
    simpa only [map_mul,eval_X] using mul b raw hp (input b raw w i)

theorem polynomial_entries (N : Net (MvPolynomial I A)) :
    Entries b raw (fun x=>eval (fun i=>(raw i x : A))) N :=
  fun w=>⟨fun v x=>polynomial b raw (N.lval v x) w,
    fun v x=>polynomial b raw (N.rval v x) w⟩

end Paper7.NativePrograms

namespace Paper7.NativeOrder

open TruncatedProbeMenu NativeCauchy NativeShadow NativeNetwork NativePrograms Polynomial
open scoped Polynomial

variable {I X : Type} {f : Base[X]} (hf : f.Monic) (hd : 0<f.natDegree) (ell : ℕ)

theorem evaluation_compatible (z : I→Coeff f ell) :
    Compatible (source hf hd ell I) (numericOrder hf hd ell) (MvPolynomial.eval z) := by
  refine ⟨rfl,rfl,?_⟩
  apply RingHom.ext
  intro v
  exact (MvPolynomial.eval_C v).symm

variable {ell H p : ℕ} {N : Net (MvPolynomial I (Coeff f ell))}
  (raw : I→X→ℤ) (T : Run (source hf hd ell I) H p N)

noncomputable def explicitWords (x : X) (w : ℕ) : NativeWords.Word (Coeff f ell) w :=
  Run.inputWords (twoBasis hf hd ell) (numericOrder hf hd ell)
    (MvPolynomial.eval (fun i=>(raw i x : Coeff f ell))) T w

theorem explicit_program :
    Coordinates (twoBasis hf hd ell) raw (List.replicate T.quotientDepth T.poleMax) (p+1)
      (fun x=>explicitWords hf hd raw T x (p+1)) :=
  (Run.original_input_program (twoBasis hf hd ell) raw
    (fun x=>MvPolynomial.eval (fun i=>(raw i x : Coeff f ell))) (numericOrder hf hd ell)
    (fun _=>evaluation_compatible hf hd ell _) (toRational_injective hf ell) T
    (polynomial_entries (twoBasis hf hd ell) raw N)).1

theorem explicit_correct (x : X) :
    explicitWords hf hd raw T x (p+1)=NativeWords.reduce (Coeff f ell) (p+1)
      (MvPolynomial.eval (fun i=>(raw i x : Coeff f ell)) (contraction N)) :=
  (Run.input_root (twoBasis hf hd ell) (numericOrder hf hd ell)
    (MvPolynomial.eval (fun i=>(raw i x : Coeff f ell)))
    (evaluation_compatible hf hd ell _) (toRational_injective hf ell) T).2

theorem explicit_legal (x : X) :
    Run.inputLegal (twoBasis hf hd ell) (numericOrder hf hd ell)
      (MvPolynomial.eval (fun i=>(raw i x : Coeff f ell))) T (p+1) :=
  (Run.input_root (twoBasis hf hd ell) (numericOrder hf hd ell)
    (MvPolynomial.eval (fun i=>(raw i x : Coeff f ell)))
    (evaluation_compatible hf hd ell _) (toRational_injective hf ell) T).1

#print axioms evaluation_compatible
#print axioms explicit_program
#print axioms explicit_correct
#print axioms explicit_legal

end Paper7.NativeOrder
