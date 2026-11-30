import Paper7.AlgebraGraphProjection
import Paper7.AlgebraBalancedObstruction

/-! The upper-left square grid with the actual horizontal and vertical edge
enumerations is an endpoint-preserving subgraph of every larger square. -/

namespace Paper7.BalancedFactors.Square

open Grid EuclideanCuts

private def pairEmbedding {A B C D : Type} (a : A ↪ C) (b : B ↪ D) : (A × B) ↪ (C × D) :=
  ⟨fun x => (a x.1,b x.2),fun _ _ he => Prod.ext (a.injective (congrArg Prod.fst he)) (b.injective (congrArg Prod.snd he))⟩

def squareSubgraph {n N : ℕ} (h : n≤N) : Subgraph (@ends n) (@ends N) where
  vert := pairEmbedding (Fin.castLEEmb (Nat.succ_le_succ h)) (Fin.castLEEmb (Nat.succ_le_succ h))
  edge := Function.Embedding.sumMap
    (pairEmbedding (Fin.castLEEmb (Nat.succ_le_succ h)) (Fin.castLEEmb h))
    (pairEmbedding (Fin.castLEEmb h) (Fin.castLEEmb (Nat.succ_le_succ h)))
  ends e b := by
    rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> cases b <;> rfl

theorem square_projection {n N q : ℕ} (h : n≤N) (base : Fin q) (K : Type) [Field K] :
    Subgraph.substitution (squareSubgraph h) base (graphPolynomial (@ends N) (fun _ => q) : Poly _ K)=
      graphPolynomial (@ends n) (fun _ => q) := Subgraph.graph_projection _ _

#print axioms squareSubgraph
#print axioms square_projection

end Paper7.BalancedFactors.Square
