import Paper7.NewtonDenseMinimum

/-! Run the optimum scan and the constructor on the same shared difference
tensor. The input program is called once per rectangular node in total. -/

namespace Paper7.DenseNewton.AddressArithmetic

open Paper7.FinitePrecision Paper7.TreeDescent Paper7.HomogeneousCompilation
open scoped BigOperators

structure OptimumRun (r : ℕ) where
  queries : ℕ
  exponent : ℕ
  graph : Circuit ℤ (Fin r) Unit

def attain (r : ℕ) (n : Fin r → ℕ) (p : ℕ) (f : Box n → Word p) : OptimumRun r :=
  let ns := shape r n
  let dif := differences r n p f
  let a := (fromTensor r n p dif.2.value).1
  let K := a+p
  let bank := prepare K ns
  let values := sample ns fun k => makeCoefficient K ns bank.bank k (scaled a p (entry ns dif.2.value k))
  let w := width K n
  let divs := (strides w ns).value.2
  let b := fun k => ((entry ns values.value ((address r n).symm k)).val : ℤ)
  ⟨dif.1,a,.seq (panels r n) ((sumExpr ns.prod (fun i => termExpr r n b (typedNode w r n divs i))).compile)⟩

theorem attained_minimum (r : ℕ) (n : Fin r → ℕ) (pos : ∀i,0<n i) (p : ℕ) (f : Box n → Word p)
    (lift : Box n → ℤ) (h : ∀x,(lift x : Word p)=f x) :
    let out := attain r n p f
    let a := out.exponent
    out.queries=∏i,n i ∧ a=terminalPrice p lift ∧
      out.graph.gates=2*(∑i,n i)+(r+2)*(∏i,n i) ∧
      ∀x : Box n, let y := out.graph.evalMap (Int.castRingHom (Word (a+p))) (fun i=>(x i).val) ()
                  2^a ∣ y.val ∧ publicShift p a y=f x := by
  let t := attain r n p f
  let a := t.exponent
  have count : t.queries=∏i,n i := (original_differences r n p f lift h).1
  have optimum_ : a=terminalPrice p lift := optimum r n p f lift h
  have same : t.graph=numerator r n (integerCoefficients r n p a f) := built r n pos p a f
  have correct := original r n p a f lift h optimum_.symm.le
  refine ⟨count,optimum_,?_,?_⟩
  · change t.graph.gates=_
    rw [same,numerator_gates]
  · intro x
    change 2^a ∣ (t.graph.evalMap (Int.castRingHom (Word (a+p))) (fun i => (x i).val) ()).val ∧
      publicShift p a (t.graph.evalMap (Int.castRingHom (Word (a+p))) (fun i=>(x i).val) ())=f x
    rw [same]
    exact correct.2.2 x

end Paper7.DenseNewton.AddressArithmetic
#print axioms Paper7.DenseNewton.AddressArithmetic.attained_minimum
