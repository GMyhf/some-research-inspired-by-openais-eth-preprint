import Paper7.CircuitOracleCompactFormulaFootprint
import Paper7.WordMultiTapeCuboidMemory
import Paper7.CircuitLanguageFamilyFileTransducer

namespace Paper7.CircuitLanguages.Relativized.PairGrid
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter Flat Preparation.FamilyFile

def limits (R H : Term k):Fin (k+3)→Term k:=Fin.lastCases (.constant 2) (Fin.lastCases H (Fin.lastCases R Term.var))
def base (R H : Term k) (F : Formula (k+3)):=FormulaFootprint.fence F (limits R H)
def grid (R H : Term k) (F : Formula (k+3)):Grid k:=⟨base R H F,R,H,.constant 2⟩
def end_ (R H : Term k) (F : Formula (k+3)):=(base R H F).plus (R.times (H.times (.constant 2)))
def paint (R H : Term k) (F : Formula (k+3)):Family k:=(Cuboid.table (grid R H F) F).compile (end_ R H F)
def cell (b i : Term k) (j : ℕ):=(b.plus (i.times (.constant 2))).plus (.constant j)
def selection (R H : Term k) (F : Formula (k+3)):Selection k:=
  ⟨R.times H,cell (base R H F).up (.var (Fin.last k)) 0,cell (base R H F).up (.var (Fin.last k)) 1⟩
theorem sufficient (R H : Term k) (v : Fin k→ℕ) (t h j : ℕ) (rt:t<R.eval v) (rh:h<H.eval v) (rj:j<2):
    ∀i,env v t h j i≤((limits R H) i).eval v:=by
  intro i
  cases i using Fin.lastCases with
  | last=>simpa only [env,extend,limits,Fin.lastCases_last,Term.eval] using rj.le
  | cast i=>
    cases i using Fin.lastCases with
    | last=>simpa only [env,extend,limits,Fin.lastCases_castSucc,Fin.lastCases_last] using rh.le
    | cast i=>
      cases i using Fin.lastCases with
      | last=>simpa only [env,extend,limits,Fin.lastCases_castSucc,Fin.lastCases_last] using rt.le
      | cast i=>simp only [env,extend,limits,Fin.lastCases_castSucc,Term.eval,le_refl]

theorem actual (R H : Term k) (F : Formula (k+3)) (v : Fin k→ℕ) (old : ℤ→Bool):
    let M:=rows 0 old ((paint R H F).rows v);let b:=(base R H F).eval v
    ∀t<R.eval v,∀h<H.eval v,∀j<2,M (index b (H.eval v) 2 t h j)=F.value (env v t h j) old:=by
  let b:=(base R H F).eval v
  let w:=H.eval v
  let count:=R.eval v
  let f:=fun t h j=>F.value (env v t h j) old
  let model:=Cuboid.view old b w 2 f
  let G:=grid R H F
  have before:=Cuboid.view_before old b w 2 f
  have limit:G.base.eval v+G.times.eval v*(G.levels.eval v*G.width.eval v)≤(end_ R H F).eval v:=by
    change _≤(end_ R H F).eval v
    dsimp only [G,grid,end_,Term.plus,Term.eval,Bin.eval]
    rw [Term.times_value,Term.times_value];rfl
  have computed:=Cuboid.memory G F v (end_ R H F) old model limit before
  have checked:∀t<G.times.eval v,∀h<G.levels.eval v,∀j<G.width.eval v, UniformTableau.correctAt model
      ⟨index (G.base.eval v) (G.levels.eval v) (G.width.eval v) t h j,F.tree (env v t h j)⟩:=by
    intro t ht h hh j hj
    have safe:=FormulaFootprint.safe F (limits R H) v (env v t h j) (sufficient R H v t h j ht hh hj)
    have idx : b ≤ index b w 2 t h j:=by unfold index;omega
    have eq:=(F.tree (env v t h j)).congr_mem model old b safe (fun i hi=>(before i hi).symm)
    exact ⟨(F.tree _).increase idx safe,eq.trans (Cuboid.view_cell old b w 2 f t h j hh hj).symm⟩
  have C:=computed checked
  dsimp only
  intro t ht h hh j hj
  let p:=index b w 2 t h j
  have small:p<b+count*(w*2):=(Cuboid.level_end b w 2 t h j hh hj).trans_le (Nat.add_le_add_left
    (Nat.mul_le_mul_right (w*2) (show t+1≤count from ht)) b)
  exact (C p small).trans (Cuboid.view_cell old b w 2 f t h j hh hj)

end Paper7.CircuitLanguages.Relativized.PairGrid
#print axioms Paper7.CircuitLanguages.Relativized.PairGrid.actual



