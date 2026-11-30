import Paper7.FinitePrecisionPromiseStages

/-! The exact private instruction grammar used by the frozen native
program. There is no reciprocal instruction, upward representative,
digit observation or data-dependent branch in this grammar. -/

namespace Paper7.NativePrograms

open FinitePrecision

inductive PrivateProgram {I X : Type} (raw : I→X→ℤ) : List ℕ→(w : ℕ)→(X→Word w)→Prop
  | input (w : ℕ) (i : I) : PrivateProgram raw [] w (fun x=>(raw i x : Word w))
  | constant (caps : List ℕ) (w : ℕ) (z : ℤ) : PrivateProgram raw caps w (fun _=>(z : Word w))
  | add {caps w f g} : PrivateProgram raw caps w f → PrivateProgram raw caps w g →
      PrivateProgram raw caps w (fun x=>f x+g x)
  | sub {caps w f g} : PrivateProgram raw caps w f → PrivateProgram raw caps w g →
      PrivateProgram raw caps w (fun x=>f x-g x)
  | mul {caps w f g} : PrivateProgram raw caps w f → PrivateProgram raw caps w g →
      PrivateProgram raw caps w (fun x=>f x*g x)
  | project {caps w v f} (hw : v ≤ w) : PrivateProgram raw caps w f →
      PrivateProgram raw caps v (fun x=>narrow hw (f x))
  | keep {caps w f} (c : ℕ) : PrivateProgram raw caps w f → PrivateProgram raw (c::caps) w f
  | quotient {caps w a c f} (ac : a ≤ c) : PrivateProgram raw caps (a+w) f →
      (∀x,2^a∣(f x).val) → PrivateProgram raw (c::caps) w (fun x=>publicShift w a (f x))

theorem PrivateProgram.promise {I X : Type} {raw : I→X→ℤ} {caps w f}
    (h : PrivateProgram raw caps w f) : PromisePrecision.Program raw caps w f := by
  induction h with
  | input w i => exact .input w i
  | constant caps w z => exact .constant caps w z
  | add _ _ ih ih' => exact ih.add ih'
  | sub _ _ ih ih' => exact ih.sub ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | project hw _ ih => exact ih.project hw
  | keep c _ ih => exact ih.keep c
  | quotient ac _ legal ih => exact .quotient ac ih legal

#print axioms PrivateProgram.promise

end Paper7.NativePrograms
