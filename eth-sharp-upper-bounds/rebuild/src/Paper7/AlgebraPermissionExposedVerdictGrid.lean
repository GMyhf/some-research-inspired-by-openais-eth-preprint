import Paper7.AlgebraPermissionExposedBlockRun
import Paper7.WordMultiTapeFormulaCuboid

/-! A complete three-coordinate table whose cell computation is a
genuine dynamically bounded RAM family. The inner predicates may reuse
higher cells while every earlier output byte remains available. -/
namespace Paper7.PermissionExposedVerdictGrid
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  CircuitLanguages.Preparation.ResidueVerdict PermissionExposedBlockRun

def program (g:Cuboid.Grid d) (F:Family (d+3)):Family d:=
  .each g.times (.each g.levels.up (.each g.width.up.up F))

theorem computed (N:ℕ) (g:Cuboid.Grid d) (F:Family (d+3)) (v:Fin d→ℕ) (raw:ℤ→Bool) (bit:ℕ→Bool)
    (source:N≤g.base.eval v)
    (cells:∀t<g.times.eval v,∀h<g.levels.eval v,∀j<g.width.eval v,
      Works N F g.dest (Cuboid.env v t h j) raw (bit (Cuboid.index 0 (g.levels.eval v) (g.width.eval v) t h j))):
    Provides N (g.base.eval v) (g.times.eval v*(g.levels.eval v*g.width.eval v)) (program g F) v raw bit:=by
  let b:=g.base.eval v;let H:=g.levels.eval v;let W:=g.width.eval v
  have leaf (t:ℕ) (ht:t<g.times.eval v) (h:ℕ) (hh:h<H):
      Provides N (b+t*(H*W)+h*W) W (.each g.width.up.up F) (extend (extend v t) h) raw
        (fun j=>bit (t*(H*W)+(h*W+j))):=by
    have lo:N≤b+t*(H*W)+h*W:=by change N≤g.base.eval v+_+_;omega
    have result_:=across N (b+t*(H*W)+h*W) 1 g.width.up.up F (extend (extend v t) h) raw (fun j=>bit (t*(H*W)+(h*W+j))) lo (by
      intro j hj
      have hj':j<W:=by simpa only [Term.lifted] using hj
      have dst:g.dest.eval (Cuboid.env v t h j)=b+t*(H*W)+h*W+j*1:=by rw [Cuboid.destination,Nat.mul_one];rfl
      apply single _ _ g.dest F _ raw _ dst
      have law:=cells t ht h hh j hj'
      simpa only [Cuboid.index,Nat.zero_add,Nat.mul_one,Nat.add_zero,Nat.add_assoc,H,W] using law)
    simpa only [Term.lifted,Nat.mul_one] using result_
  have row (t:ℕ) (ht:t<g.times.eval v):
      Provides N (b+t*(H*W)) (H*W) (.each g.levels.up (.each g.width.up.up F)) (extend v t) raw
        (fun i=>bit (t*(H*W)+i)):=by
    have lo:N≤b+t*(H*W):=by change N≤g.base.eval v+_;omega
    have result_:=across N (b+t*(H*W)) W g.levels.up (.each g.width.up.up F) (extend v t) raw (fun i=>bit (t*(H*W)+i)) lo (by
      intro h hh;exact leaf t ht h (by simpa only [Term.lifted] using hh))
    simpa only [Term.lifted] using result_
  exact across N b (H*W) g.times _ v raw bit source row

#print axioms computed
end Paper7.PermissionExposedVerdictGrid
