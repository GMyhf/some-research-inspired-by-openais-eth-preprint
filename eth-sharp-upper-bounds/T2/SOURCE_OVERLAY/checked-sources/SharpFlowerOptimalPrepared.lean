import SharpFlowerOptimalRelabel
import SharpFlowerPreparedRank

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7.MainSparse

variable {k : ℕ} {V : Type} [DecidableEq V]

/-- The checked ordinary scan's report names a legal arbitrary-optimal
source branch, without requiring equality to the source choice function. -/
theorem PreparedRank.source_branch (x : PreparedRank k) (e : Fin x.scan.n ≃ Lit V)
    (wide : ∀ C∈x.scan.rows, (C : Finset (Fin x.scan.n)).card≤k)
    (split : x.winner.branch) :
    Optimal (transportForm x.scan e) x.current.M
      (x.winner.digits.target,transportClause e (heart k x.winner.hearth)) := by
  have unique : x.scan.rows.Nodup := x.current.request.rawRows.semantic.1
  exact optimum_of_numeric x.scan e unique wide split.2

theorem PreparedRank.source_stop (x : PreparedRank k) (e : Fin x.scan.n ≃ Lit V)
    (wide : ∀ C∈x.scan.rows, (C : Finset (Fin x.scan.n)).card≤k)
    (stop : ¬x.winner.branch) :
    ∀ c H, ¬violation (transportForm x.scan e) x.current.M c H := by
  have unique : x.scan.rows.Nodup := x.current.request.rawRows.semantic.1
  have le := ETHSharpOuter.PhysicalGreedy.best_count_fit x.scan.cost ((k+1)*(k+1)) x.scan.limit
  have ge : (k+1)*(k+1) ≤ (x.scan.incumbent x.scan.limit).2 := by
    by_contra! h
    exact stop ⟨x.fuel_pos,h⟩
  exact no_violation_of_sentinel x.scan e unique wide (Nat.le_antisymm le ge)

#print axioms PreparedRank.source_branch
#print axioms PreparedRank.source_stop
end ETHSharpOuter.SparseDfs.Flower

