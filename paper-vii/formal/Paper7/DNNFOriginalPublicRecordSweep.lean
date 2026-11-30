import Paper7.DNNFOriginalPublicRecordPlanes

/-! Each record plane is printed and executed by one rectangular
template. A formula only reads the previously verified shared prefix;
temporary writes from another row cannot change its result. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter

def Plane.grid (p : Plane) (g : Geometry d) (b : Term d) : Cuboid.Grid d:=⟨b,g.rowTotal,p.level g,p.columns g⟩
def Plane.end_ (p : Plane) (g : Geometry d) (b : Term d):=b.plus (g.rowTotal.times ((p.level g).times (p.columns g)))
def Plane.body (p : Plane) (g : Geometry d):=p.bit g.up.up.up (Cuboid.tick d) (Cuboid.level d) (Cuboid.column d)
def Plane.sweep (p : Plane) (g : Geometry d) (b : Term d):=(Cuboid.table (p.grid g b) (p.body g)).compile (p.end_ g b)

def Plane.At (p : Plane) (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w b : ℕ) (mem : ℤ→Bool):=
  ∀i<g.rowTotal.eval v,∀h<height w p,∀j<widthOf (addressWidth m) (2^w) p,
    mem (Cuboid.index b (height w p) (widthOf (addressWidth m) (2^w) p) i h j)=p.data s F w i h j

theorem later_bit (f : Formula d) (v : Fin d→ℕ) (m n : ℤ→Bool) (D dst : ℕ) (b : Bool) (old : f.Yields v m D b)
    (prefix_:agree D m n) (grow:D≤dst) : f.Yields v n dst b:=
  ⟨(f.tree v).increase grow old.1,((f.tree v).congr_mem m n D old.1 prefix_).symm.trans old.2⟩

theorem Plane.limits {s : Shape (Fin m)} {F : CNF (Fin m)} (p : Plane) (g : Geometry d) (geo:Exact g v s F w) (b : Term d) :
    let R:=p.grid g b
    R.times.eval v=Origins.Operand.rowCount (postorder s).length w ∧ R.levels.eval v=height w p ∧
    R.width.eval v=widthOf (addressWidth m) (2^w) p ∧ Cuboid.stop R v=(p.end_ g b).eval v:=by
  obtain ⟨levels,cols⟩:=sizes p g geo
  simp only [Plane.grid,Plane.end_,Geometry.rowTotal,Cuboid.stop,Term.plus,Term.eval,Bin.eval,Term.times_value,
    geo.events,geo.width,levels,cols,Origins.Operand.rowCount,and_self]

theorem plane_run {s : Shape (Fin m)} {F : CNF (Fin m)} (p : Plane) (g : Geometry d) (geo:Exact g v s F w) (good : Proper s F w)
    (db:Banks g v s F w src orig) (old : ℤ→Bool) (same:agree (g.afterEdges.eval v) orig old) (b : Term d) (space:g.afterEdges.eval v≤b.eval v):
    let mem:=rows 0 old ((p.sweep g b).rows v)
    agree (b.eval v) mem old ∧ p.At g v s F w (b.eval v) mem:=by
  let grid:=p.grid g b
  obtain ⟨count_,levels,cols,end_⟩:=p.limits g geo b
  have whole:=Cuboid.independent grid (p.body g) v (p.end_ g b) old (p.data s F w) end_.le (by
    intro mem keep i hi h hh j hj
    let e:=Cuboid.env v i h j
    let G:=g.up.up.up
    have geo':Exact G e s F w:=((geo.up i).up h).up j
    have full:Banks G e s F w src orig:=((db.up i).up h).up j
    obtain ⟨ti,lh,cj⟩:=Cuboid.selections v i h j
    have value_:=plane_bit p G geo' good full (Cuboid.tick d) (Cuboid.level d) (Cuboid.column d)
      (by change (Cuboid.tick d).eval (Cuboid.env v i h j)<_;rw [ti];exact hi.trans_eq count_)
      (by change (Cuboid.level d).eval (Cuboid.env v i h j)<_;rw [lh];exact hh.trans_eq levels)
      (by change (Cuboid.column d).eval (Cuboid.env v i h j)<_;rw [cj];exact hj.trans_eq cols)
    have tail_:G.afterEdges.eval e=g.afterEdges.eval v:=
      ((updated g.up.up (extend (extend v i) h) j).afterEdges.trans (updated g.up (extend v i) h).afterEdges).trans (updated g v i).afterEdges
    have dst : g.afterEdges.eval v≤Cuboid.index (grid.base.eval v) (grid.levels.eval v) (grid.width.eval v) i h j:=
      space.trans (by change b.eval v≤b.eval v+_+_+_;omega)
    rw [tail_,show (Cuboid.tick d).eval e=i from ti,show (Cuboid.level d).eval e=h from lh,show (Cuboid.column d).eval e=j from cj] at value_
    exact later_bit _ _ orig mem _ _ _ value_ (fun k hk=>(same k hk).trans (keep k (hk.trans_le space))) dst)
  refine ⟨whole.2,?_⟩
  intro i hi h hh j hj
  have value_:=whole.1 i hi h (hh.trans_eq levels.symm) j (hj.trans_eq cols.symm)
  rw [show grid.levels.eval v=height w p from levels,show grid.width.eval v=widthOf (addressWidth m) (2^w) p from cols] at value_
  exact value_

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.plane_run
