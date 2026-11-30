import Paper7.DNNFOriginalPublicSourceArities

/-! Every normalized input field precedes the first child-stack cell.
The fixed geometry's number of live rows is calculated from the
measured bag count and the true width of the original decomposition. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open SourceTape SourceTape.BagSource Origins OrdinaryFile.Writer

def Geometry.nodes (g : Geometry d):=nodeCount g.bags g.width

theorem nodes_value {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ) (geo:Exact g v s F w):
    g.nodes.eval v=(plan s F w).layout.count:=by
  simp only [Geometry.nodes,nodeCount,Term.minus,Term.plus,Term.eval,Bin.eval,Term.times_value,geo.bags,geo.width,true_count]

theorem capacity {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ) (geo:Exact g v s F w):
    g.nodes.eval v≤g.rowTotal.eval v:=by
  rw [nodes_value g v geo]
  have eq:=congrArg List.length (file_arities s F w)
  rw [List.length_map,encoded_length] at eq
  rw [←eq]
  have bound:=Operand.row_bound s w
  simpa only [Geometry.rowTotal,Term.times_value,Term.plus,Term.eval,Bin.eval,geo.events,geo.width,Operand.rowCount] using bound

theorem next_mono (g : Geometry d) (v : Fin d→ℕ) (ps : List Plane) (b : Term d):b.eval v≤(nextStart g b ps).eval v:=by
  induction ps generalizing b with
  | nil=>exact le_rfl
  | cons p ps ih=>exact (Nat.le_add_right (b.eval v) _).trans (ih (p.end_ g b))

theorem file_end (g : Geometry d) (v : Fin d→ℕ) (ps : List Plane) (b : Term d) (p : Plane) (loc : Term d)
    (part:(p,loc)∈directory g b ps):(p.end_ g loc).eval v≤(nextStart g b ps).eval v:=by
  induction ps generalizing b with
  | nil=>cases part
  | cons q qs ih=>
    change (p,loc)∈(q,b)::directory g (q.end_ g b) qs at part
    rcases List.mem_cons.mp part with pair|rest
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj pair
      exact next_mono g v qs _
    · exact ih _ rest

theorem inside_record {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ) (geo:Exact g v s F w)
    (i : ℕ) (hi:i<(plan s F w).layout.count) (p : RecordPin (addressWidth m) w):
    recordAddress g v w (addressWidth m) i p<g.afterRecords.eval v:=by
  let q:=pinPlane p
  have last_:=file_end g v planeList g.afterEdges q (g.recordStart q) (positioned g q)
  obtain ⟨lev,col⟩:=sizes q g geo
  have top:=capacity g v geo
  rw [nodes_value g v geo] at top
  have h:pinLevel p<height w q ∧ pinColumn p<widthOf (addressWidth m) (2^w) q:=by
    cases p with
    | coordinate v=>exact ⟨v.1.isLt,BagScan.fit _⟩
    | kind k=>exact ⟨by change 0<1;decide,(kindIndex k).isLt⟩
    | label j=>exact ⟨by change 0<1;decide,j.isLt⟩
    | allowed r=>exact ⟨by change 0<1;decide,r.isLt⟩
  have at_:=Cuboid.inside ((g.recordStart q).eval v) (g.rowTotal.eval v) (height w q) (widthOf (addressWidth m) (2^w) q)
    i (pinLevel p) (pinColumn p) (hi.trans_le top) h.1 h.2
  apply at_.trans_le
  simpa only [Plane.end_,Term.plus,Term.eval,Bin.eval,Term.times_value,lev,col,Geometry.afterRecords] using last_

theorem kind_space {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ) (geo:Exact g v s F w):
    (g.recordStart .kinds).eval v+g.nodes.eval v*4≤g.afterRecords.eval v:=by
  have upper:=file_end g v planeList g.afterEdges .kinds _ (positioned g .kinds)
  have h:=Nat.mul_le_mul_right 4 (capacity g v geo)
  apply (Nat.add_le_add_left h _).trans
  simpa only [Plane.end_,Term.plus,Term.eval,Bin.eval,Term.times_value,Plane.level,Plane.columns,Nat.one_mul,Geometry.afterRecords] using upper

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.inside_record
