import SharpFlowerOptimalTree
import SharpSparseTraceSemantics

namespace ETHSharpOuter.SparseDfs
open Paper7.MainSparse

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Streaming counter with ghost terminal history: the actual running
sum and the consumed-leaf invariant do not depend on choice among tied
optimal branches. Witness tree is not retained by an ordinary machine. -/
theorem finished_optimal {F : Form V} {T : Paper7.MainSparse.Tree V} (k : ℕ) (hk : 2≤k)
    (anti : antichain F) (safe : clean F) (width : widthAtMost F k)
    (tree : OptimalTree (optimalParameter k (Fintype.card V)) F T)
    (w : (V→Bool)→ℕ) (states : ℕ→List (Paper7.MainSparse.Tree V)×ℕ) (n : ℕ)
    (initial : states 0=([T],0)) (exhausted : (states n).1=[])
    (calls : ∀ j<n, LogicalStep (fun G=>weight G w) (states j) (states (j+1))) :
    n=T.nodes ∧ (states n).2=weight F w ∧
      let v:=Fintype.card V
      let M:=optimalParameter k v
      n≤4*(depthConstant k M*v+1)*2^(v/ETHSharpOuter.quota (optimalScale v)) := by
  obtain ⟨u,v⟩ := traversal_semantics (fun G=>weight G w) states n calls
  simp only [initial,exhausted,pending,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.zero_add,Nat.add_zero] at u
  simp only [initial,exhausted,leafMoney,List.flatMap_nil,List.flatMap_cons,List.append_nil,List.map_nil,
    List.sum_nil,Nat.zero_add,Nat.add_zero] at v
  rw [tree.weighted w] at v
  refine ⟨u.symm,v.symm,?_⟩
  rw [←u]
  exact tree.sharp k hk anti safe width

#print axioms finished_optimal
end ETHSharpOuter.SparseDfs


