import Paper7.DNNFOriginalPublicRecordFormula

/-! An extra public loop coordinate leaves every measured original
address fixed. This allows one actual row program to read the shared
multi-stage banks from all of its nested rectangular loops. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter UniformTableau
open SourceTape.BagSource Origins

set_option maxRecDepth 8192

def Geometry.up (g : Geometry d) : Geometry (d+1):=
  ⟨g.size.up,g.start.up,g.digits.up,g.width.up,g.masks.up,g.events.up,g.bags.up⟩

theorem Exact.up (a : Exact g v s F w) (j : ℕ):Exact g.up (extend v j) s F w:=by
  constructor <;> simp only [Geometry.up,Term.lifted] <;> first | exact a.size | exact a.room | exact a.digits | exact a.width | exact a.masks | exact a.events | exact a.bags

theorem reader_frame (M : Reader q k) (v : Fin d→ℕ) (v' : Fin e→ℕ) (n T : Term d) (n' T' : Term e)
    (first:n'.eval v'=n.eval v) (clock:T'.eval v'=T.eval v):
    (M.limit n' T').eval v'=(M.limit n T).eval v:=by
  simp only [Reader.limit,ScatteredInput.footprint,GeneralTableau.scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count,window_value,first,clock]

theorem reader_port (M : Reader q k) (v : Fin d→ℕ) (v' : Fin e→ℕ) (n T : Term d) (n' T' : Term e)
    (first:n'.eval v'=n.eval v) (clock:T'.eval v'=T.eval v) (i : Fin k) (j : Fin 8):
    (M.cell n' T' i j).eval v'=(M.cell n T i j).eval v:=by
  simp only [Reader.cell,ScatteredInput.resultCell,laneTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,base_value,window_value,first,clock]

theorem up_clocks (g : Geometry d) (v : Fin d→ℕ) (x : ℕ):
    (widthCost g.up.size).eval (extend v x)=(widthCost g.size).eval v ∧
    (localCost g.up.size g.up.masks).eval (extend v x)=(localCost g.size g.masks).eval v:=by
  simp only [Geometry.up,widthCost,localCost,clock_value,spare,Term.times_value,Term.plus,Term.eval,Bin.eval,Term.lifted,and_self]

structure Consistent (g : Geometry d) (v : Fin d→ℕ) (x : ℕ) : Prop where
  pre : g.up.pre.eval (extend v x)=g.pre.eval v
  local_ : g.up.localAt.eval (extend v x)=g.localAt.eval v
  output : g.up.output.eval (extend v x)=g.output.eval v
  parents : g.up.parents.eval (extend v x)=g.parents.eval v
  afterBanks : g.up.afterBanks.eval (extend v x)=g.afterBanks.eval v
  afterEdges : g.up.afterEdges.eval (extend v x)=g.afterEdges.eval v

theorem updated (g : Geometry d) (v : Fin d→ℕ) (x : ℕ):Consistent g v x:=by
  let u:=extend v x
  have a:g.up.start.eval u=g.start.eval v:=Term.lifted .. 
  obtain ⟨c,d_⟩:=up_clocks g v x
  have mid:(middle g.up.size g.up.start).eval u=(middle g.size g.start).eval v:=reader_frame structureReader v u g.start (widthCost g.size) g.up.start (widthCost g.up.size) a c
  have pre:g.up.pre.eval u=g.pre.eval v:=reader_frame localReader v u (middle g.size g.start) (localCost g.size g.masks) (middle g.up.size g.up.start) (localCost g.up.size g.up.masks) mid d_
  have local_:g.up.localAt.eval u=g.localAt.eval v:=reader_port localReader v u (middle g.size g.start) (localCost g.size g.masks) (middle g.up.size g.up.start) (localCost g.up.size g.up.masks) mid d_ LocalScanner.memoryTape 0
  have events:g.up.events.eval u=g.events.eval v:=Term.lifted ..
  have width:g.up.width.eval u=g.width.eval v:=Term.lifted ..
  have digits:g.up.digits.eval u=g.digits.eval v:=Term.lifted ..
  have output:g.up.output.eval u=g.output.eval v:=by
    simp only [Geometry.output,Operand.nextSpace,Operand.tableGrid,Term.plus,Term.eval,Bin.eval,Term.times_value,
      Operand.end_value,Operand.inc,pre,events,width]
  have grid (b : Term d) (b' : Term (_+1)) (eq_:b'.eval u=b.eval v):(g.up.gridEnd b').eval u=(g.gridEnd b).eval v:=by
    simp only [Geometry.gridEnd,Geometry.rowTotal,Geometry.slotWidth,Term.plus,Term.eval,Bin.eval,Term.times_value,eq_,events,width,digits]
  have parents:g.up.parents.eval u=g.parents.eval v:=grid _ _ output
  have banks:g.up.afterBanks.eval u=g.afterBanks.eval v:=grid _ _ parents
  refine ⟨pre,local_,output,parents,banks,?_⟩
  change g.up.afterEdges.eval u=g.afterEdges.eval v
  simp only [Geometry.afterEdges,Geometry.rowTotal,Geometry.tile,Geometry.spanTerm,Geometry.slotWidth,Term.plus,Term.eval,Bin.eval,Term.times_value,banks,events,width,digits]

theorem Banks.up {g : Geometry d} (db : Banks g v s F w raw mem) (x : ℕ):Banks g.up (extend v x) s F w raw mem:=by
  have c:=updated g v x
  have pc:=(up_clocks g v x).2
  constructor
  · constructor
    · change agree (g.start.up.eval (extend v x)) mem raw
      rw [Term.lifted];exact db.original.preserved
    · intro z hz;rw [pc] at hz;rw [c.local_];exact db.original.localCell z hz
    · intro i hi h hh j hj;rw [c.pre];exact db.original.descriptor i hi h hh j hj
  · intro i hi;rw [c.output,c.parents];exact db.coordinates i hi
  · intro i hi h hh;rw [c.afterBanks];exact db.stages i hi h hh

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Banks.up
