import Paper7.CircuitOracleCompactHeader

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter

def autoFormula (N : Term k):Formula (k+3):=autoFirst N.up.up.up (column k)
def autoRows (N f tmp : Term k):Family k:=(Cuboid.table (sourceGrid N f) (autoFormula N)).compile tmp
theorem autoFlags (N f tmp : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (B : ℕ) (typed:FirstZero old B) (bn:B≤N.eval v)
    (fi:(N.eval v+N.eval v+1)*3+2≤f.eval v) (width:(N.eval v+1+N.eval v)*3+2≤f.eval v) (scratch:f.eval v+N.eval v≤tmp.eval v):
    agree (f.eval v+N.eval v) (rows 0 old ((autoRows N f tmp).rows v)) (flagModel old (f.eval v) (N.eval v) B):=by
  let model_:=flagModel old (f.eval v) (N.eval v) B
  let G:=sourceGrid N f
  have space:G.base.eval v+G.times.eval v*(G.levels.eval v*G.width.eval v)≤tmp.eval v:=by
    change f.eval v+1*(1*N.eval v)≤_;simpa only [Nat.one_mul] using scratch
  have seeded:agree (G.base.eval v) old model_:=Cuboid.view_before old _ 1 _ _
  have body:=Cuboid.memory G (autoFormula N) v tmp old model_ space seeded
  have checked:∀t<G.times.eval v,∀h<G.levels.eval v,∀j<G.width.eval v,UniformTableau.correctAt model_
      ⟨index (G.base.eval v) (G.levels.eval v) (G.width.eval v) t h j,(autoFormula N).tree (env v t h j)⟩:=by
    intro t ht h hh j hj
    change t<1 at ht;change h<1 at hh;change j<N.eval v at hj
    obtain rfl:t=0:=by omega
    obtain rfl:h=0:=by omega
    have col:=(selections v 0 0 j).2.2
    have safe:=(auto_safe N.up.up.up (column k) (env v 0 0 j) (f.eval v))
    rw [raised,col] at safe
    have S:=safe (by omega) width
    have lo:f.eval v ≤ index (f.eval v) 1 (N.eval v) 0 0 j:=by unfold index;omega
    have good:=(detected N.up.up.up (column k) (env v 0 0 j) old B typed)
    rw [raised,col] at good
    specialize good bn
    refine ⟨(Formula.tree _ _).increase lo S,?_⟩
    have same:=((autoFormula N).tree (env v 0 0 j)).congr_mem model_ old (f.eval v) S (fun i hi=>(seeded i hi).symm)
    exact same.trans (good.trans (Cuboid.view_cell old _ 1 (N.eval v) (fun _ _ l=>flag old B l) 0 0 j (by decide) hj).symm)
  have all_:=body checked
  change agree (_+1*(1*N.eval v)) _ _ at all_
  simpa only [Nat.one_mul] using all_
end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.autoFlags



