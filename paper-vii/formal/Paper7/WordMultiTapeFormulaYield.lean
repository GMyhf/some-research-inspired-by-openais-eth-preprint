import Paper7.WordMultiTapeTableauMotion

/-! A value certificate also records that every compiled read precedes
the destination. Public-index branches require the selected code and
a data-dependent Boolean choice requires both of its source circuits. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree.Formula
open CounterCode.Stmt.Emitter UniformTableau

def Yields (f : Formula d) (v : Fin d→ℕ) (m : ℤ→Bool) (dst : ℕ) (b : Bool) :=
  f.safe v dst ∧ f.value v m=b

theorem fixed_yields (b : Bool) (v : Fin d→ℕ) (m : ℤ→Bool) (dst : ℕ) :
    (Formula.fixed b).Yields v m dst b:=⟨trivial,rfl⟩

theorem bit_yields (e : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) {dst : ℕ} {b : Bool}
    (safe_ : e.eval v<dst) (value_ : m (e.eval v)=b) : (Formula.bit e).Yields v m dst b:=⟨safe_,value_⟩

theorem branch_yields (x y : Term d) (A B : Formula d) (v : Fin d→ℕ) (m : ℤ→Bool) (dst : ℕ) (b : Bool)
    (yes : x.eval v=y.eval v→A.Yields v m dst b) (no : x.eval v≠y.eval v→B.Yields v m dst b) :
    (Formula.branch x y A B).Yields v m dst b:=by
  by_cases eq_ : x.eval v=y.eval v
  · simpa only [Yields,safe,value,tree,if_pos eq_] using yes eq_
  · simpa only [Yields,safe,value,tree,if_neg eq_] using no eq_

theorem choose_yields (k A B : Formula d) {v : Fin d→ℕ} {m : ℤ→Bool} {dst : ℕ} {k' a b : Bool}
    (key : k.Yields v m dst k') (sa : A.Yields v m dst a) (sb : B.Yields v m dst b) :
    (choose k A B).Yields v m dst (if k' then a else b):=by
  refine ⟨⟨⟨key.1,sa.1⟩,key.1,sb.1⟩,?_⟩
  rw [choose_value,key.2,sa.2,sb.2]

end Paper7.WordSimulation.MultiTape.BooleanTree.Formula
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Formula.choose_yields
