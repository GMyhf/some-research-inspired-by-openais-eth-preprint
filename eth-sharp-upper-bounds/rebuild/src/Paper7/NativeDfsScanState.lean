import Paper7.NativeDfsPrefixBank

/-! The child table writer retains the geometry of the parent and
the power grid. Prefixes are genuinely allocated after that geometry. -/
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphTable NativeGraphTrial NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBarePhysicalField PermissionBareRecordRelation

structure Counted (P:Ports k) (b u top:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64):Prop where
  ready:Ready P v m cap a x y
  powers:Powers m (b.eval v) (u.eval v) cap
  vertices_:Grid (top.eval v) (V+B) (vertices x y D G) m
  edges_:Grid (top.eval v+width (V+B)) (E+E) (halfEdges x y D G) m
  room:top.eval v+width (V+B)+width (E+E)≤cap

theorem Counted.lifted (h:Counted P b u top v m cap x y D G) (j:ℕ):
    Counted P.up b.up u.up top.up (extend v j) m cap x y D G:=by
  exact ⟨h.ready.lifted j,by simpa only [Term.lifted] using h.powers,
    by simpa only [Term.lifted] using h.vertices_,by simpa only [Term.lifted] using h.edges_,
    by simpa only [Term.lifted] using h.room⟩

def endAddr (P:Ports k) (top:Term k):Term k:=after (after top (numV P)) (numH P)

theorem retained (P:Ports k) (b u d g src:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (ready:Ready P v m (src.eval v) a x y)
    (D:Fin a) (G:Fin 64) (di:d.eval v=D.val) (gi:g.eval v=G.val) (pow_:Powers m (b.eval v) (u.eval v) (src.eval v)) (fits:W a≤u.eval v):
    let out:=rows 0 m ((prefixTables P b u d g src).rows v)
    Counted P b u src v out ((endAddr P src).eval v) x y D G:=by
  let C:=src.eval v;let cap:=(endAddr P src).eval v;let out:=rows 0 m ((prefixTables P b u d g src).rows v)
  obtain ⟨keep,vertices_,edges_⟩:=grids P b u d g src v m x y ready D G di gi pow_ fits
  have cap_:cap=C+width (V+B)+width (E+E):=by
    simp only [cap,endAddr,after_,numV,numH,Term.plus,Term.eval,Bin.eval,ready.sizes_.1,ready.sizes_.2.1,ready.sizes_.2.2.1];rfl
  have le_:C≤cap:=by rw [cap_];omega
  have same:Ready P v out cap a x y:=by
    refine ⟨ready.sizes_,ready.count,NativeGraphTrial.pin_freeze x y m out C cap _ ready.edge keep le_,?_,ready.room.trans le_,?_⟩
    · intro i hi w hw;obtain ⟨safe,value⟩:=ready.labels_ i hi w hw;exact ⟨safe.trans_le le_,(keep _ safe).trans value⟩
    · intro c hc i hi j hj
      have safe:cell (slot (P.table.eval v) E c) E i j<C:=(accessible (P.table.eval v) E (classes a) c i j hc hi hj).trans_le ready.room
      exact (keep _ safe).trans (ready.ranks_ c hc i hi j hj)
  refine ⟨same,?_,vertices_,edges_,cap_.ge⟩
  intro i hi j hj;obtain ⟨h,e⟩:=pow_ i hi j hj;exact ⟨h.trans_le le_,(keep _ h).trans e⟩

end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.retained
