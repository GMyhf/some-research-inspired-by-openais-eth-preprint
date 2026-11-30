import Paper7.WordMultiTapeCuboidReadOnly

/-! A four-index finite table with a chronological first coordinate.
The last two counters stay distinct all the way down to emitted RAM
rows, so the source needs no division primitive to compute its cells. -/
namespace Paper7.PermissionExposedGrid4
open WordSimulation.MultiTape BooleanTree Interpreter UniformTableau CounterCode.Stmt.Emitter

structure Grid (d:ℕ) where
  base:Term d
  times:Term d
  levels:Term d
  cols:Term d
  width:Term d

def index (b H C W i h c t:ℕ):=b+i*(H*(C*W))+h*(C*W)+c*W+t
def addr (b H C W i h c t:Term d):=
  (((b.plus (i.times (H.times (C.times W)))).plus (h.times (C.times W))).plus (c.times W)).plus t
def env (v:Fin d→ℕ) (i h c t:ℕ):=extend (extend (extend (extend v i) h) c) t
def timeT (d:ℕ):Term (d+4):=(Term.var (Fin.last d)).up.up.up
def levelT (d:ℕ):Term (d+4):=(Term.var (Fin.last (d+1))).up.up
def colT (d:ℕ):Term (d+4):=(Term.var (Fin.last (d+2))).up
def lastT (d:ℕ):Term (d+4):=.var (Fin.last (d+3))
def lift4 (a:Term d):=a.up.up.up.up
def site (g:Grid d):=addr (lift4 g.base) (lift4 g.levels) (lift4 g.cols) (lift4 g.width)
  (timeT d) (levelT d) (colT d) (lastT d)
def table (g:Grid d) (f:Formula (d+4)):Schema d:=
  .each g.times (.each g.levels.up (.each g.cols.up.up (.each g.width.up.up.up (.set (site g) f))))
def entries (I H C W:ℕ) (f:ℕ→ℕ→ℕ→ℕ→α):List α:=
  (List.range I).flatMap fun i=>(List.range H).flatMap fun h=>(List.range C).flatMap fun c=>(List.range W).map (f i h c)

theorem evaluate (b H C W i h c t:Term d) (v:Fin d→ℕ):(addr b H C W i h c t).eval v=
    index (b.eval v) (H.eval v) (C.eval v) (W.eval v) (i.eval v) (h.eval v) (c.eval v) (t.eval v):=by
  simp only [addr,Term.plus,Term.times_value,Term.eval,Bin.eval,index]

theorem selection (v:Fin d→ℕ) (i h c t:ℕ):
    (timeT d).eval (env v i h c t)=i ∧ (levelT d).eval (env v i h c t)=h ∧
    (colT d).eval (env v i h c t)=c ∧ (lastT d).eval (env v i h c t)=t:=by
  simp only [timeT,levelT,colT,lastT,env,Term.lifted,Term.eval,extend,Fin.lastCases_last,and_self]
theorem lifted (a:Term d) (v:Fin d→ℕ) (i h c t:ℕ):(lift4 a).eval (env v i h c t)=a.eval v:=by
  simp only [lift4,env,Term.lifted]
theorem destination (g:Grid d) (v:Fin d→ℕ) (i h c t:ℕ):(site g).eval (env v i h c t)=
    index (g.base.eval v) (g.levels.eval v) (g.cols.eval v) (g.width.eval v) i h c t:=by
  rw [site,evaluate,lifted,lifted,lifted,lifted]
  obtain ⟨a,b,d,e⟩:=selection v i h c t
  rw [a,b,d,e]

theorem enumerated (g:Grid d) (f:Formula (d+4)) (v:Fin d→ℕ):
    (table g f).tasks v=entries (g.times.eval v) (g.levels.eval v) (g.cols.eval v) (g.width.eval v)
      (fun i h c t=>⟨index (g.base.eval v) (g.levels.eval v) (g.cols.eval v) (g.width.eval v) i h c t,
        f.tree (env v i h c t)⟩):=by
  simp only [table,Schema.tasks,Term.lifted,entries,UniformTableau.single_map]
  congr 1;funext i;congr 1;funext h;congr 1;funext c;congr 1;funext t
  exact congrArg (fun a=>Assignment.mk a _) (destination g v i h c t)

theorem flat (b I H C W:ℕ):entries I H C W (index b H C W)=List.range' b (I*(H*(C*W))):=by
  have line (i h c:ℕ):(List.range W).map (index b H C W i h c)=List.range' (b+i*(H*(C*W))+h*(C*W)+c*W) W:=by
    rw [List.range'_eq_map_range];rfl
  simp only [entries,line,UniformTableau.tiled_range]

theorem order (g:Grid d) (f:Formula (d+4)) (v:Fin d→ℕ):
    ((table g f).tasks v).map Assignment.dst=List.range' (g.base.eval v) (g.times.eval v*(g.levels.eval v*(g.cols.eval v*g.width.eval v))):=by
  rw [enumerated,←flat (g.base.eval v) (g.times.eval v) (g.levels.eval v) (g.cols.eval v) (g.width.eval v)]
  simp only [entries,List.map_flatMap,List.map_map,Function.comp_def]

theorem memory (g:Grid d) (f:Formula (d+4)) (v:Fin d→ℕ) (u:Term d) (old ref_:ℤ→Bool)
    (cap:g.base.eval v+g.times.eval v*(g.levels.eval v*(g.cols.eval v*g.width.eval v))≤u.eval v)
    (seed:agree (g.base.eval v) old ref_)
    (cells:∀i<g.times.eval v,∀h<g.levels.eval v,∀c<g.cols.eval v,∀t<g.width.eval v,
      correctAt ref_ ⟨index (g.base.eval v) (g.levels.eval v) (g.cols.eval v) (g.width.eval v) i h c t,
        f.tree (env v i h c t)⟩):
    agree (g.base.eval v+g.times.eval v*(g.levels.eval v*(g.cols.eval v*g.width.eval v)))
      (rows 0 old (((table g f).compile u).rows v)) ref_:=by
  let sch:=table g f
  have loc:=order g f v
  have length_: (sch.tasks v).length=g.times.eval v*(g.levels.eval v*(g.cols.eval v*g.width.eval v)):=by
    simpa only [List.length_map,List.length_range'] using congrArg List.length loc
  have checked (a:Assignment) (live:a∈sch.tasks v):correctAt ref_ a:=by
    rw [show sch=table g f from rfl,enumerated] at live
    obtain ⟨i,hi,z⟩:=List.mem_flatMap.mp live
    obtain ⟨h,hh,z⟩:=List.mem_flatMap.mp z
    obtain ⟨c,hc,z⟩:=List.mem_flatMap.mp z
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp z
    exact cells _ (List.mem_range.mp hi) _ (List.mem_range.mp hh) _ (List.mem_range.mp hc) _ (List.mem_range.mp ht)
  rw [←length_] at cap ⊢
  exact fresh_memory sch v u old ref_ _ (length_.symm ▸ loc) (fun a h=>(checked a h).1)
    (fun a h=>(checked a h).2) seed cap

#print axioms memory
end Paper7.PermissionExposedGrid4
