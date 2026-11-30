import Paper7.HamiltonianUniversal
import Paper7.HamiltonianSoft
import Paper7.TruthPins
import Paper7.HomogeneousCompilation

/-! S5 on the exact original pins. The canonical formalizer only supplies
its Boolean values through the pinned CNF and its separate multilinearity.
The output is an actual shared division-free circuit. -/
noncomputable section
namespace Paper7.Synthesis.CanonicalCycle
open PermanentEncoding HamiltonianWitness HamiltonianFamily HamiltonianSoft
open SharedCircuit TreeDescent MvPolynomial
open scoped Classical BigOperators
variable {K : Type} [Field K] {N:ℕ}

def verifier (G:Fin N→Fin N→Bool) (root:Fin N):=
  MatchingCircuit.hamiltonian (src G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) root

theorem verifier_iff (G:Fin N→Fin N→Bool) (root:Fin N) (x:Edge G→Bool):
    (verifier G root).eval x=true ↔ selected x∈family (src G) (dst G):=by
  rw [verifier,MatchingCircuit.hamiltonian_correct (src G) (dst G) _ _
    (GraphEdgeLists.mem_out G) (GraphEdgeLists.mem_incoming G),member_iff]
  constructor
  · rintro ⟨cov,tour⟩;exact ⟨⟨⟨x,cov⟩,tour⟩,rfl⟩
  · rintro ⟨⟨⟨z,cov⟩,tour⟩,eq⟩
    have same:z=x:=selected_injective eq
    subst z;exact ⟨cov,tour⟩

def count (G:Fin N→Fin N→Bool) (root:Fin N) (x:Edge G→Bool):=
  Nat.card {y:_//DefinitionalCNF.Holds (TruthPins.formula (verifier G root) x) y}

theorem pinned (G:Fin N→Fin N→Bool) (root:Fin N) (x:Edge G→Bool):
    count G root x=if selected x∈family (src G) (dst G) then 1 else 0:=by
  unfold count;simp only [TruthPins.exact_count,verifier_iff]

theorem gate_bound (G:Fin N→Fin N→Bool) (root:Fin N):
    (verifier G root).length≤40*(N+1)^3:=MatchingCircuit.actual_cubic G root

theorem canonical (G:Fin N→Fin N→Bool) (root:Fin N) (P:MvPolynomial (Edge G) K)
    (multi:∀e,P.degreeOf e≤1)
    (correct:∀x:Edge G→Bool,eval (fun e=>if x e then (1:K) else 0) P=(count G root x:K)):
    P=soft (src G) (dst G):=by
  apply boolean_unique _ _ _ multi;intro x;rw [correct,pinned];split_ifs <;>simp

theorem extract {S:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N)
    (p:Program (ArithGate (Edge G) K) S) (i:Fin S)
    (multi:∀e,(p.formal.values X i).degreeOf e≤1)
    (correct:∀x:Edge G→Bool,eval (fun e=>if x e then (1:K) else 0) (p.formal.values X i)=(count G root x:K)):
    ∃c:Circuit K (Edge G) Unit,c.gates≤2*S*(N+1)^2 ∧
      c.evalMap C X ()=hard (src G) (dst G):=by
  refine ⟨HomogeneousCompilation.extract N p i,HomogeneousCompilation.extract_cost ..,?_⟩
  rw [HomogeneousCompilation.extract_polynomial,canonical G root _ multi correct,soft_component]

def embed (G:Fin N→Fin N→Bool) (e:Edge G):Wire K (Fin N×Fin N):=.inl e.val

theorem graph_hard (G:Fin N→Fin N→Bool):
    ArithmeticProjection.project (embed (K:=K) G) (hard (src G) (dst G))=
      HamiltonianPolynomial.polynomial G X:=by
  unfold hard
  simp only [map_sum,map_prod,ArithmeticProjection.project_X,embed,Wire.evalMap,Sum.elim_inl]
  exact actual_graph G X

theorem graph_circuit {S:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N)
    (p:Program (ArithGate (Edge G) K) S) (i:Fin S)
    (multi:∀e,(p.formal.values X i).degreeOf e≤1)
    (correct:∀x:Edge G→Bool,eval (fun e=>if x e then (1:K) else 0) (p.formal.values X i)=(count G root x:K)):
    ∃c:Circuit K (Fin N×Fin N) Unit,c.gates≤2*S*(N+1)^2 ∧
      c.evalMap C X ()=HamiltonianPolynomial.polynomial G X:=by
  obtain ⟨c,fee,result⟩:=extract G root p i multi correct
  exact ⟨ArithmeticProjection.circuit (embed G) c,(ArithmeticProjection.cost ..).le.trans fee,
    (ArithmeticProjection.correct ..).trans (congrArg _ result |>.trans (graph_hard G))⟩

end Paper7.Synthesis.CanonicalCycle
#print axioms Paper7.Synthesis.CanonicalCycle.pinned
#print axioms Paper7.Synthesis.CanonicalCycle.canonical
#print axioms Paper7.Synthesis.CanonicalCycle.graph_circuit
