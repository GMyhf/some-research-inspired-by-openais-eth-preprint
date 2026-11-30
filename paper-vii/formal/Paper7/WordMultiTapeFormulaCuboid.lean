import Paper7.WordMultiTapeFormulaFreshMemory
import Paper7.WordMultiTapeTableauEnumeration
import Paper7.WordMultiTapeTableauCheck

/-! A rectangular three-index table is laid out in chronological order.
The fixed schema emits every address, so correctness of the individual
earlier-cell reads gives the actual contents of the entire output bank. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree.Cuboid
open CounterCode.Stmt.Emitter Interpreter UniformTableau

structure Grid (d : ℕ) where
  base : Term d
  times : Term d
  levels : Term d
  width : Term d

def index (b H W t h j : ℕ):=b+t*(H*W)+h*W+j

def operand (b H W t h j : Term d):=((b.plus (t.times (H.times W))).plus (h.times W)).plus j

theorem operand_value (b H W t h j : Term d) (v : Fin d→ℕ) :
    (operand b H W t h j).eval v=index (b.eval v) (H.eval v) (W.eval v) (t.eval v) (h.eval v) (j.eval v):=by
  simp only [operand,Term.plus,Term.eval,Bin.eval,Term.times_value,index]

def tick (d : ℕ) : Term (d+3):=(Term.var (Fin.last d)).up.up
def level (d : ℕ) : Term (d+3):=(Term.var (Fin.last (d+1))).up
def column (d : ℕ) : Term (d+3):=.var (Fin.last (d+2))
def env (v : Fin d→ℕ) (t h j : ℕ):=extend (extend (extend v t) h) j

theorem selections (v : Fin d→ℕ) (t h j : ℕ) :
    (tick d).eval (env v t h j)=t ∧ (level d).eval (env v t h j)=h ∧ (column d).eval (env v t h j)=j:=by
  simp only [tick,level,column,env,Term.lifted,Term.eval,extend,Fin.lastCases_last,and_self]

theorem raised (e : Term d) (v : Fin d→ℕ) (t h j : ℕ) : e.up.up.up.eval (env v t h j)=e.eval v:=by
  simp only [env,Term.lifted]

def Grid.dest (p : Grid d):=operand p.base.up.up.up p.levels.up.up.up p.width.up.up.up (tick d) (level d) (column d)

theorem destination (p : Grid d) (v : Fin d→ℕ) (t h j : ℕ) :
    p.dest.eval (env v t h j)=index (p.base.eval v) (p.levels.eval v) (p.width.eval v) t h j:=by
  unfold Grid.dest
  rw [operand_value,raised,raised,raised]
  obtain ⟨a,b,c⟩:=selections v t h j
  rw [a,b,c]

def table (p : Grid d) (F : Formula (d+3)) : Schema d:=
  .each p.times (.each p.levels.up (.each p.width.up.up (.set p.dest F)))

def entries (T H W : ℕ) (f : ℕ→ℕ→ℕ→α) :=
  (List.range T).flatMap (fun t=>(List.range H).flatMap (fun h=>(List.range W).map (f t h)))

theorem enumerates (p : Grid d) (F : Formula (d+3)) (v : Fin d→ℕ) :
    (table p F).tasks v=entries (p.times.eval v) (p.levels.eval v) (p.width.eval v)
      (fun t h j=>⟨index (p.base.eval v) (p.levels.eval v) (p.width.eval v) t h j,F.tree (env v t h j)⟩):=by
  simp only [table,Schema.tasks,Term.lifted,entries,UniformTableau.single_map]
  unfold env at *
  congr 1;funext t;congr 1;funext h;congr 1;funext j
  exact congrArg (fun n=>Assignment.mk n _) (destination p v t h j)

theorem flat_order (b T H W : ℕ) : entries T H W (index b H W)=List.range' b (T*(H*W)):=by
  unfold entries index
  have row (t h : ℕ) : (List.range W).map (fun j=>b+t*(H*W)+h*W+j)=List.range' (b+t*(H*W)+h*W) W:=by
    rw [List.range'_eq_map_range]
  simp only [row,UniformTableau.tiled_range]

theorem order (p : Grid d) (F : Formula (d+3)) (v : Fin d→ℕ) :
    ((table p F).tasks v).map Assignment.dst=List.range' (p.base.eval v) (p.times.eval v*(p.levels.eval v*p.width.eval v)):=by
  rw [enumerates,←flat_order _ _ (p.levels.eval v) _]
  simp only [entries,List.map_flatMap,List.map_map,Function.comp_def]

theorem checked (p : Grid d) (F : Formula (d+3)) (v : Fin d→ℕ) (P : Assignment→Prop)
    (proveCell : ∀t<p.times.eval v,∀h<p.levels.eval v,∀j<p.width.eval v,
      P ⟨index (p.base.eval v) (p.levels.eval v) (p.width.eval v) t h j,F.tree (env v t h j)⟩) :
    ∀a∈(table p F).tasks v,P a:=by
  intro a ha
  rw [enumerates] at ha
  obtain ⟨t,ht,q⟩:=List.mem_flatMap.mp ha
  obtain ⟨h,hh,q⟩:=List.mem_flatMap.mp q
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp q
  exact proveCell _ (List.mem_range.mp ht) _ (List.mem_range.mp hh) _ (List.mem_range.mp hj)

theorem memory (p : Grid d) (F : Formula (d+3)) (v : Fin d→ℕ) (scratch : Term d) (old model : ℤ→Bool)
    (cap : p.base.eval v+p.times.eval v*(p.levels.eval v*p.width.eval v)≤scratch.eval v)
    (seed : agree (p.base.eval v) old model)
    (cells : ∀t<p.times.eval v,∀h<p.levels.eval v,∀j<p.width.eval v,correctAt model
      ⟨index (p.base.eval v) (p.levels.eval v) (p.width.eval v) t h j,F.tree (env v t h j)⟩) :
    agree (p.base.eval v+p.times.eval v*(p.levels.eval v*p.width.eval v))
      (rows 0 old (((table p F).compile scratch).rows v)) model:=by
  let c:=table p F
  have ord:=order p F v
  have len : (c.tasks v).length=p.times.eval v*(p.levels.eval v*p.width.eval v):=by
    simpa only [List.length_map,List.length_range'] using congrArg List.length ord
  have checks:=checked p F v (correctAt model) cells
  rw [←len] at cap ⊢
  exact fresh_memory c v scratch old model _ (len.symm ▸ ord) (fun a h=>(checks a h).1) (fun a h=>(checks a h).2) seed cap

end Paper7.WordSimulation.MultiTape.BooleanTree.Cuboid
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Cuboid.memory
