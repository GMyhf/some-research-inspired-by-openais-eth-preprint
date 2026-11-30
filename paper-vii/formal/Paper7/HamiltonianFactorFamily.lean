import Paper7.HamiltonianFactorWeights

/-! Bounded-arity polynomial-size families of factor graphs yield actual
polynomial projections to the standard complete directed HC family. -/
noncomputable section
namespace Paper7.HamiltonianFactor
open DefinitionalCNF TreeDescent MvPolynomial HamiltonianWeights AlgebraicFamilies PolynomialBounds
open scoped BigOperators Classical
variable {K:Type} [Field K]

structure Representation (f:Family K) (a:ℕ) where
  vars:ℕ→Type
  finiteV:∀n,Fintype (vars n)
  facets:ℕ→Type
  finiteF:∀n,Fintype (facets n)
  alphabet:ℕ→Type
  finiteA:∀n,Fintype (alphabet n)
  ports:∀n,facets n→Fin a→vars n
  weight:∀n,facets n→Tuple a (alphabet n)→Wire K (f.Var n)
attribute [instance] Representation.finiteV Representation.finiteF Representation.finiteA

def Representation.Paid {f:Family K} {a:ℕ} (r:Representation f a):Prop:=
  Bounded (fun n=>Fintype.card (r.vars n)) ∧ Bounded (fun n=>Fintype.card (r.facets n)) ∧
  Bounded (fun n=>Fintype.card (r.alphabet n))
def Representation.Correct {f:Family K} {a:ℕ} (r:Representation f a):Prop:=
  ∀n,(∑ x : (r.vars n → r.alphabet n),∏g:r.facets n,Wire.evalMap C X (r.weight n g (x∘r.ports n g)))=f.polynomial n

def Representation.cnf {f:Family K} {a:ℕ} (r:Representation f a) (small:r.Paid) (correct:r.Correct):CNFWitness f:=by
  let B:=fun n=>Bit (r.vars n) (r.facets n) (r.alphabet n) a
  let e:=fun n=>Fintype.equivFin (B n)
  let src:=fun n=>formula (A:=r.alphabet n) (r.ports n)
  refine {
    count := fun n => Fintype.card (B n)
    formula := fun n => DefinitionalCNF.rename (e n) (src n)
    weight := fun n j => weights (r.weight n) ((e n).symm j)
    var_bound := ?_
    clauses := ?_
    occurrences := ?_
    exact_ := ?_ }
  · simp only [B,Bit,Tuple,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact add (mul small.1 small.2.2) (mul small.2.1 (power small.2.2 a))
  · apply PolynomialBounds.mono (g:=fun n=>clauseCap (Fintype.card (r.vars n)) (Fintype.card (r.facets n)) (Fintype.card (r.alphabet n)) a)
    · intro n;rw [CNFRenumber.clauses];exact (size _).1
    · unfold clauseCap
      repeat' first|exact small.1|exact small.2.1|exact small.2.2|apply add|apply mul|apply power|apply const
  · apply PolynomialBounds.mono (g:=fun n=>literalCap (Fintype.card (r.vars n)) (Fintype.card (r.facets n)) (Fintype.card (r.alphabet n)) a)
    · intro n;unfold PermissionDiagonalOrder.total;rw [CNFRenumber.literals];exact (size _).2
    · unfold literalCap
      repeat' first|exact small.1|exact small.2.1|exact small.2.2|apply add|apply mul|apply power|apply const
  · intro n;trans ∑x:{x//Holds (src n) x},∏j,Wire.evalMap C X (weights (r.weight n) j (x.val j))
    · convert CNFRenumber.weighted (src n) (e n) (fun j b=>Wire.evalMap C X (weights (r.weight n) j b)) using 1 <;> apply Finset.sum_congr <;> first |ext x;simp |intro _ _;rfl
    · exact (weighted (r.ports n) (r.weight n)).trans (correct n)

def Representation.projection {f:Family K} {a:ℕ} (r:Representation f a) (small:r.Paid) (correct:r.Correct):
    Projection f (HamiltonianUniversal.HC K):=family (r.cnf small correct)

end Paper7.HamiltonianFactor
#print axioms Paper7.HamiltonianFactor.Representation.projection
