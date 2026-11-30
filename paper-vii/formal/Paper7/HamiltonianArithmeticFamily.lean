import Paper7.HamiltonianFlowClosed
import Paper7.HamiltonianCircuitSource
import Paper7.HamiltonianBooleanFamily

/-! A true shared arithmetic witness, with only its final semantic degree
bounded, gives a polynomial-size family of literal-weight Boolean CNFs. -/
noncomputable section
namespace Paper7.HamiltonianCompleteness
open HamiltonianLedger HamiltonianFactor HamiltonianNetwork HamiltonianWeights MvPolynomial TreeDescent AlgebraicFamilies PolynomialBounds
open scoped BigOperators Classical
variable {K:Type} [Field K]

def arithmetic {g:Family K} (c:∀n,Circuit K (g.Var n) Unit) (small:Bounded (fun n=>(c n).gates))
    (degree:Bounded (fun n=>(g.polynomial n).totalDegree)) (computed:∀n,(c n).evalMap C X ()=g.polynomial n):CNFWitness g:=by
  choose m cap p i val using fun n=>HamiltonianRegisters.original (c n)
  let k:=fun n=>(g.polynomial n).totalDegree
  let tab:=fun n=>closed (p n) (i n) (k n)
  let r:Representation g 5:={
    vars := fun n=>Nodes (p n) (k n)
    finiteV := fun _=>inferInstance
    facets := fun n=>(tab n).F
    finiteF := fun _=>inferInstance
    alphabet := fun n=>Alphabet (k n+1)
    finiteA := fun _=>inferInstance
    ports := fun n=>(tab n).ports
    weight := fun n=>(tab n).weight }
  have length_:Bounded m:=PolynomialBounds.mono cap (add (mul (const 3) small) (const 1))
  refine r.cnf ⟨?_,?_,?_⟩ ?_
  · exact PolynomialBounds.mono (fun n=>(closed_size (p n) (i n) (k n)).1)
      (add (add length_ (const 1)) (power (add length_ (const 3)) 2))
  · exact PolynomialBounds.mono (fun n=>(closed_size (p n) (i n) (k n)).2)
      (add (add length_ (const 2)) (mul (add length_ (const 2)) (add (add length_ (add degree (const 1))) (const 3))))
  · change Bounded (fun n=>Fintype.card (Fin (k n+1+1)))
    simp only [Fintype.card_fin];exact add (add degree (const 1)) (const 1)
  · intro n
    have agree:= (val n).trans (computed n)
    have allowed:((p n).formal.values X (i n)).totalDegree≤k n+1:=by rw [agree];exact Nat.le_succ _
    exact (allSum (fun _=>rfl)).trans ((HamiltonianLedger.polynomial (p n) (i n) (k n) allowed).trans agree)

end Paper7.HamiltonianCompleteness
#print axioms Paper7.HamiltonianCompleteness.arithmetic
