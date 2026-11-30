import Paper7.HamiltonianUniversal
import Paper7.FinitePrecisionCorrelatedCompose

/-! Closure of the actual bounded-degree VNP witness under a polynomial
projection, with the input variables substituted and the Boolean witnesses
kept. In particular the standard complete graph Hamiltonian family is in VNP. -/
noncomputable section
namespace Paper7.HamiltonianMembership
open TreeDescent MvPolynomial AlgebraicFamilies PolynomialBounds
open scoped BigOperators Classical
variable {K I J A:Type} [Field K]

def lift (w:J→Wire K I):J⊕A→Wire K (I⊕A):=Sum.elim (fun j=>(w j).map Sum.inl id) (fun a=>.inl (.inr a))

theorem degree (w:J→Wire K I) (P:MvPolynomial J K):
    (ArithmeticProjection.project w P).totalDegree≤P.totalDegree:=by
  have small (j:J):(Wire.evalMap C X (w j)).totalDegree≤1:=by
    cases e:w j with |inl i=>simp [Wire.evalMap] |inr k=>simp [Wire.evalMap]
  simpa only [RingHom.comp_id,mul_one,ArithmeticProjection.project] using
    CorrelatedDegree.substitute_degree (RingHom.id K) (fun j=>Wire.evalMap C X (w j)) 1 small P

def witness {f g:Family K} (p:Projection f g) (v:Witness g):Witness f where
  Aux n:=v.Aux (p.index n)
  finite _:=inferInstance
  circuit n:=ArithmeticProjection.circuit (lift (p.wires n)) (v.circuit (p.index n))

theorem specialize (w:J→Wire K I) (c:Circuit K (J⊕A) Unit) (y:A→Bool):
    (ArithmeticProjection.circuit (lift w) c).evalMap C
      (Sum.elim X (fun a=>C (BooleanSection.bitValue (y a)))) ()=
    ArithmeticProjection.project w (c.evalMap C (Sum.elim X (fun a=>C (BooleanSection.bitValue (y a)))) ()):=by
  let π:=ArithmeticProjection.project w
  have eq:π.comp C=C:=by ext k;simp [π]
  rw [BooleanSelectors.map_eval,eq]
  apply congrArg (fun x=>c.evalMap C x ())
  funext z;rcases z with j|u
  · cases e:w j <;>simp [Circuit.evalMap,lift,Wire.evalMap,e]
  · simp [Circuit.evalMap,lift,Wire.evalMap]

theorem project {f g:Family K} (p:Projection f g) (small:PFamily f) (hg:VNP g):VNP f:=by
  obtain ⟨_,v,aux,cost,deg,value⟩:=hg
  refine ⟨small,witness p v,comp aux p.bounded,?_,?_,?_⟩
  · simpa only [witness,ArithmeticProjection.cost] using comp cost p.bounded
  · apply PolynomialBounds.mono (g:=fun n=>((v.circuit (p.index n)).evalMap C X ()).totalDegree) _ (comp deg p.bounded)
    intro n;change ((ArithmeticProjection.circuit _ _).evalMap C X ()).totalDegree≤_
    rw [ArithmeticProjection.correct];exact degree ..
  · intro n;change (∑y:v.Aux (p.index n)→Bool,(ArithmeticProjection.circuit (lift (p.wires n)) _).evalMap _ _ ())=_
    trans ∑y:v.Aux (p.index n)→Bool,ArithmeticProjection.project (p.wires n) ((v.circuit (p.index n)).evalMap C (Sum.elim X (fun a=>C (BooleanSection.bitValue (y a)))) ())
    · exact Finset.sum_congr rfl fun y _=>specialize (p.wires n) _ y
    · rw [←map_sum,value,p.correct]

theorem graph_degree (n:ℕ):((HamiltonianUniversal.HC K).polynomial n).totalDegree≤n+1:=by
  unfold HamiltonianUniversal.HC HamiltonianPolynomial.polynomial
  apply totalDegree_finsetSum_le;intro f _
  apply (totalDegree_finset_prod _ _).trans;simp

theorem pfamily:PFamily (HamiltonianUniversal.HC K):=by
  refine ⟨?_,PolynomialBounds.mono graph_degree (add identity (const 1))⟩
  change Bounded (fun n=>Fintype.card (Fin (n+1)×Fin (n+1)))
  simpa only [Fintype.card_prod,Fintype.card_fin] using mul (add identity (const 1)) (add identity (const 1))
theorem member:VNP (HamiltonianUniversal.HC K):=
  project HamiltonianUniversal.toSoft pfamily (VerifierFamilies.soft_VNP _ HamiltonianUniversal.polynomial_boolean)

end Paper7.HamiltonianMembership
#print axioms Paper7.HamiltonianMembership.project
#print axioms Paper7.HamiltonianMembership.member
