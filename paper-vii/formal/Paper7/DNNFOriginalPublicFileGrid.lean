import Paper7.DNNFOriginalPublicFileDispatch

/-! A single uniform row program writes both physical output lanes for
every packet position, using the original input dictionary, gate bus,
projection endpoint, and optional liveness bits. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

def fileGrid (p : Ports (Term d)) (c : Term d):Cuboid.Grid d:=
  ⟨cutLimit p c,(total p).plus (.constant 2),(.constant 6 : Term d).times p.bound,.constant 2⟩
def fileEnd (p : Ports (Term d)) (c : Term d):Term d:=
  let grid:=fileGrid p c
  grid.base.plus (grid.times.times (grid.levels.times grid.width))
def fileBody (p : Ports (Term d)) (c av : Term d):Formula (d+3):=
  readSlot p.up.up.up c.up.up.up av.up.up.up (Cuboid.tick d) (Cuboid.column d) sections (Cuboid.level d)
def writeSlots (p : Ports (Term d)) (c av : Term d):Family d:=
  (Cuboid.table (fileGrid p c) (fileBody p c av)).compile (fileEnd p c)

theorem grid_writes {p : Ports (Term d)} {v : Fin d→ℕ} {c av : Term d} {D : DAG (V⊕W) g}
    {e : V≃Fin m} {f : W≃Fin n} (X:Partition (p.values v) (c.eval v) m mode (joined e f) D old)
    (aw:av.eval v=addressWidth m):
    let K:=p.bound.eval v
    let b:=(cutLimit p c).eval v
    let out:=rows 0 old ((writeSlots p c av).rows v)
    (∀i<g+2,∀h<6*K,∀z<2,out (Cuboid.index b (6*K) 2 i h z)=
      atLane (slot K (rowsAt e (OrdinaryFile.Writer.selected mode D) i) sections h) z) ∧ agree b out old:=by
  let grid:=fileGrid p c
  let bits (i h z : ℕ):=atLane (slot (p.bound.eval v) (rowsAt e (OrdinaryFile.Writer.selected mode D) i) sections h) z
  have ht:grid.times.eval v=g+2:=congrArg (·+2) (total_count X.toGateMemory)
  have hh:grid.levels.eval v=6*p.bound.eval v:=Term.times_value ..
  have hw:grid.width.eval v=2:=rfl
  have stop_:Cuboid.stop grid v=(fileEnd p c).eval v:=by
    change _=grid.base.eval v+(grid.times.times (grid.levels.times grid.width)).eval v
    rw [Term.times_value,Term.times_value];rfl
  have filled:=Cuboid.independent grid (fileBody p c av) v (fileEnd p c) old bits stop_.le (by
    intro mem earlier i hi h hfit z zfit
    let vv:=Cuboid.env v i h z
    have cert:=((X.up i).up h).up z
    have lift:av.up.up.up.eval vv=addressWidth m:=(Cuboid.raised av v i h z).trans aw
    have value:=read_slot cert (Cuboid.tick d) (Cuboid.column d) sections (Cuboid.level d) lift
    obtain ⟨time_,level_,col_⟩:=Cuboid.selections v i h z
    have base_:(cutLimit p.up.up.up c.up.up.up).eval vv=grid.base.eval v:=by
      change (cutLimit p.up.up.up c.up.up.up).eval (extend (extend (extend v i) h) z)=_
      rw [cut_lift,cut_lift,cut_lift];rfl
    change (fileBody p c av).Yields vv old ((cutLimit p.up.up.up c.up.up.up).eval vv) _ at value
    rw [base_] at value
    change (fileBody p c av).Yields vv old (grid.base.eval v) (atLane (slot (p.bound.up.up.up.eval (Cuboid.env v i h z)) (rowsAt e (OrdinaryFile.Writer.selected mode D) ((Cuboid.tick d).eval (Cuboid.env v i h z))) sections ((Cuboid.level d).eval (Cuboid.env v i h z))) ((Cuboid.column d).eval (Cuboid.env v i h z))) at value
    rw [Cuboid.raised,time_,level_,col_] at value
    apply later_bit _ _ old mem (grid.base.eval v) _ (bits i h z) value earlier
    unfold Cuboid.index;omega)
  rw [ht,hh,hw] at filled
  exact filled

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.grid_writes
