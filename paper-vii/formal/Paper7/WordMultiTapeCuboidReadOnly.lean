import Paper7.WordMultiTapeCuboidMemory
import Paper7.WordMultiTapeFormulaYield

/-! An expression table whose inputs lie in an unchanged prefix can be
filled by one fixed row family. The theorem identifies each actual
output location and preserves every earlier address. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree.Cuboid
open CounterCode.Stmt.Emitter Interpreter

def stop (p : Grid d) (v : Fin d→ℕ):=p.base.eval v+p.times.eval v*(p.levels.eval v*p.width.eval v)

theorem inside (b T H W t h j : ℕ) (ht:t<T) (hh:h<H) (hj:j<W) :
    index b H W t h j<b+T*(H*W):=
  (level_end b H W t h j hh hj).trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right (H*W) ht) b)

theorem independent (p : Grid d) (f : Formula (d+3)) (v : Fin d→ℕ) (u : Term d) (old : ℤ→Bool) (values : ℕ→ℕ→ℕ→Bool)
    (room : stop p v≤u.eval v)
    (cells : ∀mem : ℤ→Bool,agree (p.base.eval v) old mem→∀t<p.times.eval v,∀h<p.levels.eval v,∀j<p.width.eval v,
      f.Yields (env v t h j) mem (index (p.base.eval v) (p.levels.eval v) (p.width.eval v) t h j) (values t h j)) :
    let out:=rows 0 old (((table p f).compile u).rows v)
    (∀t<p.times.eval v,∀h<p.levels.eval v,∀j<p.width.eval v,
      out (index (p.base.eval v) (p.levels.eval v) (p.width.eval v) t h j)=values t h j) ∧
    agree (p.base.eval v) out old:=by
  let b:=p.base.eval v
  let H:=p.levels.eval v
  let W:=p.width.eval v
  let model:=view old b H W values
  have prior:agree b old model:=view_before old b H W values
  have filled:=memory p f v u old model room prior (by
    intro t ht h hh j hj
    have cell:=cells model prior t ht h hh j hj
    exact ⟨cell.1,cell.2.trans (view_cell old b H W values t h j hh hj).symm⟩)
  constructor
  · intro t ht h hh j hj;exact (filled _ (inside _ _ _ _ _ _ _ ht hh hj)).trans (view_cell old b H W values t h j hh hj)
  · intro i hi
    have low:i<stop p v:=hi.trans_le (Nat.le_add_right ..)
    exact (filled i low).trans (prior i hi).symm

end Paper7.WordSimulation.MultiTape.BooleanTree.Cuboid
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Cuboid.independent
