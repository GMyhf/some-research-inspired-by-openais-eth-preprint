import Paper7.CircuitOracleCompactWordFlags
import Paper7.CircuitOracleCompactRankCompiled

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter

def flag (m : ℤ→Bool) (B p : ℕ):Bool:=live m p && (decide (num m p B<num m (B+1) B) &&
  (List.range p).all (fun i=> !(live m i && decide (digits m i B=digits m p B))))
theorem flag_iff (m : ℤ→Bool) (B p : ℕ):flag m B p=true↔Fresh m B p:=by
  simp [flag,Fresh,List.all_eq_true]
  intro _ _;apply forall_congr';intro i;apply imp_congr_right;intro _;cases live m i <;>simp

theorem first_value (p B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):(first p B).value v m=flag m (B.eval v) (p.eval v):=
  Bool.eq_iff_iff.mpr ((first_iff ..).trans (flag_iff ..).symm)

def sourceGrid (N f : Term k):Grid k:=⟨f,.constant 1,.constant 1,N⟩
def sourceFormula (B : Term k):Formula (k+3):=first (column k) B.up.up.up
def sourceRows (N B f tmp : Term k):Family k:=(Cuboid.table (sourceGrid N f) (sourceFormula B)).compile tmp
def flagModel (m : ℤ→Bool) (f N B : ℕ):=Cuboid.view m f 1 N (fun _ _ j=>flag m B j)

theorem flags (N B f tmp : Term k) (v : Fin k→ℕ) (old : ℤ→Bool)
    (fi:(N.eval v+B.eval v)*3+2≤f.eval v) (width:(B.eval v+1+B.eval v)*3+2≤f.eval v) (scratch:f.eval v+N.eval v≤tmp.eval v):
    agree (f.eval v+N.eval v) (rows 0 old ((sourceRows N B f tmp).rows v)) (flagModel old (f.eval v) (N.eval v) (B.eval v)):=by
  let model_:=flagModel old (f.eval v) (N.eval v) (B.eval v)
  let G:=sourceGrid N f
  have space:G.base.eval v+G.times.eval v*(G.levels.eval v*G.width.eval v)≤tmp.eval v:=by
    change f.eval v+1*(1*N.eval v)≤_;simpa only [Nat.one_mul] using scratch
  have seeded:agree (G.base.eval v) old model_:=Cuboid.view_before old _ 1 _ _
  have body:=Cuboid.memory G (sourceFormula B) v tmp old model_ space seeded
  have checked:∀t<G.times.eval v,∀h<G.levels.eval v,∀j<G.width.eval v,UniformTableau.correctAt model_
      ⟨index (G.base.eval v) (G.levels.eval v) (G.width.eval v) t h j,(sourceFormula B).tree (env v t h j)⟩:=by
    intro t ht h hh j hj
    change t<1 at ht;change h<1 at hh;change j<N.eval v at hj
    obtain rfl:t=0:=by omega
    obtain rfl:h=0:=by omega
    have col:=(selections v 0 0 j).2.2
    have safe:=(first_safe (column k) B.up.up.up (env v 0 0 j) (f.eval v))
    rw [raised,col] at safe
    have S:=safe (by omega) width
    have lo:f.eval v ≤ index (f.eval v) 1 (N.eval v) 0 0 j:=by unfold index;omega
    have good:=(first_value (column k) B.up.up.up (env v 0 0 j) old)
    rw [raised,col] at good
    refine ⟨(Formula.tree _ _).increase lo S,?_⟩
    have same:=((sourceFormula B).tree (env v 0 0 j)).congr_mem model_ old (f.eval v) S (fun i hi=>(seeded i hi).symm)
    exact same.trans (good.trans (Cuboid.view_cell old _ 1 (N.eval v) (fun _ _ l=>flag old (B.eval v) l) 0 0 j (by decide) hj).symm)
  have all_:=body checked
  change agree (_+1*(1*N.eval v)) _ _ at all_
  simpa only [Nat.one_mul] using all_
end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.flags


