import Paper7.CircuitOracleCompactFlagTable

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter Flat

def pipeline (N B flags base tmp : Term k):Family k:=
  .seq (sourceRows N B flags tmp) (CompactRank.rows_ flags base N tmp)
def totalCells (N : ℕ):=(N+1)*(1*(N+1))
theorem determined (N B flags_ base tmp : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool)
    (prefix_:(N.eval v+B.eval v)*3+2≤flags_.eval v) (head:(B.eval v+1+B.eval v)*3+2≤flags_.eval v)
    (between:flags_.eval v+N.eval v≤base.eval v) (space:base.eval v+totalCells (N.eval v)≤tmp.eval v):
    let mem:=rows 0 raw ((pipeline N B flags_ base tmp).rows v)
    (∀i<flags_.eval v,mem i=raw i) ∧
    (∀i<N.eval v,mem (flags_.eval v+i:ℕ)=flag raw (B.eval v) i) ∧
    ∀t≤N.eval v,∀j≤N.eval v,mem (index (base.eval v) 1 (N.eval v+1) t 0 j)=decide (CompactRank.count (flag raw (B.eval v)) t=j):=by
  let n:=N.eval v
  let base_:=base.eval v
  let f:=flags_.eval v
  let F:=flag raw (B.eval v)
  let old:=rows 0 raw ((sourceRows N B flags_ tmp).rows v)
  let exact_:=flagModel raw f n (B.eval v)
  have fs:=flags N B flags_ tmp v raw prefix_ head (between.trans ((Nat.le_add_right ..).trans space))
  change agree (f+n) old exact_ at fs
  have found(i : ℕ) (hi:i<n):old (f+i:ℕ)=F i:=by
    have db: f+i=index f 1 n 0 0 i:=by simp [index]
    rw [fs _ (by omega),db];exact Cuboid.view_cell raw f 1 n _ 0 0 i (by decide) hi
  have ranks:=CompactRank.computed flags_ base N tmp v old F found between space
  let mem:=rows 0 old ((CompactRank.rows_ flags_ base N tmp).rows v)
  change agree (base_+totalCells n) mem (CompactRank.model old base_ n F) at ranks
  have prior (i : ℕ) (hi:i<base_):mem i=old i:=by
    exact (ranks i (hi.trans_le (Nat.le_add_right _ _))).trans ((Cuboid.view_before old base_ 1 (n+1) _ i hi).symm)
  simp only [pipeline,Family.rows,rows_append]
  refine ⟨fun i hi=>?_,fun i hi=>?_,fun t ht j hj=>?_⟩
  · change mem i=raw i
    have idx:i<f:=hi
    exact (prior i (idx.trans_le ((Nat.le_add_right ..).trans between))).trans
      ((fs i (idx.trans_le (Nat.le_add_right ..))).trans ((Cuboid.view_before raw f 1 n _ i idx).symm))
  · change mem (f+i:ℕ)=F i
    exact (prior _ ((Nat.add_lt_add_left hi f).trans_le between)).trans (found i hi)
  · let idx:=index base_ 1 (n+1) t 0 j
    have small:idx<base_+totalCells n:=by
      have one:=Cuboid.before_next base_ 1 (n+1) t 0 j 0 0 (by decide) (by omega)
      have limit:t+1≤n+1:=by omega
      have le:=Nat.mul_le_mul_right (1*(n+1)) limit
      dsimp [idx,index,totalCells] at one ⊢;omega
    exact (ranks idx small).trans (Cuboid.view_cell old base_ 1 (n+1) _ t 0 j (by decide) (by omega))
end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.determined

