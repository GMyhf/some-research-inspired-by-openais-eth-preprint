import Paper7.FinitePrecisionEliminationCompiler
import Paper7.RegularPortCertificate

/-! Formal identification of the compiled circuit with the unique Boolean
multilinear representative. The other inputs remain arbitrary symbolic
coefficients throughout. -/

namespace Paper7.FactorElimination

open MvPolynomial Finset TreeDescent BooleanSection HomogeneousCompilation
open scoped BigOperators

variable {m:ℕ} {I R S:Type} [CommRing R] [CommRing S]

noncomputable def sourcePolynomial (s:Scopes m) (F:Factor R I s) (φ:R→+*S) (x:I→S) : MvPolynomial (Fin m) S :=
  ∏f:s.Label,(F f).evalMap (C.comp φ) (Sum.elim (fun i=>C (x i)) (fun j=>X j.val)) ()

theorem source_at_bits (s:Scopes m) (F:Factor R I s) (φ:R→+*S) (x:I→S) (z:Fin m→Bool) :
    eval (fun i=>bitValue (z i)) (sourcePolynomial s F φ x)=
      ∏f:s.Label,(F f).evalMap φ (Sum.elim x (fun j=>bitValue (z j.val))) () := by
  let e:=eval (fun i:Fin m=>bitValue (R:=S) (z i))
  have maps : e.comp (C.comp φ)=φ := by ext a;simp [e]
  rw [sourcePolynomial,map_prod]
  apply prod_congr rfl;intro f _
  change e ((F f).evalMap (C.comp φ) _ ())=_
  rw [←RegularPortCertificate.map_evaluation _ e,maps]
  apply congrArg (fun v=>(F f).evalMap φ v ())
  funext j;cases j <;> simp [e]

theorem canonical (s:Scopes m) (F:Factor R I s) (φ:R→+*S) (x:I→S) :
    (compile s F).evalMap (C.comp φ) (Sum.elim (fun i=>C (x i)) X) ()=
        BooleanMultilinear.linearize (sourcePolynomial s F φ x) := by
  rw [compile_value,BooleanMultilinear.linearize]
  apply sum_congr rfl;intro z _
  rw [source_at_bits,map_prod,selector,mul_comm]
  congr 1
  apply prod_congr rfl;intro f _
  rw [←RegularPortCertificate.map_evaluation φ C]
  apply congrArg (fun v=>(F f).evalMap (C.comp φ) v ())
  funext j
  cases j with
  | inl i=>rfl
  | inr j=>cases e:z j.val <;> simp [bitValue,e]

/-- Instantiate the untouched inputs by their own independent formal
indeterminates. The canonical output and the full charged bound hold
for the very same actual DAG. -/
theorem costed (s:Scopes m) (F:Factor R I s) :
    ∃P:Circuit R (I⊕Fin m) Unit,
      P.gates≤2^(width s+1)*((∑f,(F f).gates)+Fintype.card s.Label+5*m) ∧
      P.evalMap ((C:MvPolynomial I R→+*MvPolynomial (Fin m) (MvPolynomial I R)).comp C)
        (Sum.elim (fun i=>C (X i)) X) ()=
          BooleanMultilinear.linearize (sourcePolynomial s F C (X:I→MvPolynomial I R)) :=
  ⟨compile s F,compile_cost s F,canonical s F _ _⟩

#print axioms source_at_bits
#print axioms canonical
#print axioms costed
end Paper7.FactorElimination
