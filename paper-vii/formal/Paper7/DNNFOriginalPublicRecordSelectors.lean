import Paper7.DNNFOriginalPublicEdgeReadBits

/-! The selected forget label, next normalized bag, and leaf clause
value are read by uniform two-input Boolean formulas. An index in an
edge slot is read from the normalized descriptor on the same tape. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagSource.LocalTables SourceTape.BagScan Origins

def Geometry.labelBit (g : Geometry d) (i j : Term d):=
  choice g.width (g.desc i .slot (.constant 0)) (g.lost i (.constant 0) j) g.slotWidth
def Geometry.nextBit (g : Geometry d) (i u j : Term d):=
  choice g.width (g.desc i .slot (.constant 0)) (g.partial i (.constant 1) u j) g.tile
def Geometry.allowedBit (g : Geometry d) (i r : Term d):=
  choice g.bags (g.desc i .child (.constant 0)) (g.originalTruth (.constant 0) r) g.masks

theorem slot_mark (g : Geometry d) (geo : Exact g v s F w) (db : Banks g v s F w src mem) (i : Term d)
    (row:i.eval v<Operand.rowCount (postorder s).length w) (h : ℕ) (hh:h<w) :
    let z:=(g.desc i .slot (.constant 0)).eval v+h
    z<g.afterEdges.eval v ∧ mem z=decide (stageOf ((generate w (postorder s))[i.eval v]?)=some h):=by
  have below:h<Operand.rowWidth (postorder s).length w:=by unfold Operand.rowWidth;omega
  have seen:=flag_field g geo db i (.constant h) .slot row below
  have addr:(g.desc i .slot (.constant 0)).eval v+h=(g.desc i .slot (.constant h)).eval v:=by
    rw [g.desc_value geo,g.desc_value geo];simp only [Term.eval,Operand.address,Cuboid.index,Nat.add_zero]
  dsimp only;rw [addr];exact ⟨seen.1,seen.2.trans (slot_digit ..)⟩

theorem stage_lookup (r : Option (Row w)) (f : ℕ→Bool) :
    (stageOf r).elim false (fun k=>decide (k<w) && f k)=(stageOf r).elim false f:=by
  cases r with | none=>rfl | some row=>cases row <;> simp [stageOf]

theorem measured_stage (r : Option (Row w)) (n : ℕ) (correct:n=w) (f : ℕ→Bool) :
    (stageOf r).elim false (fun k=>decide (k<n) && f k)=(stageOf r).elim false f:=correct ▸ stage_lookup r f

theorem label_address {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (i j : Term d) (h : ℕ):
    (g.lost i (.constant 0) j).eval v+h*g.slotWidth.eval v=(g.lost i (.constant h) j).eval v:=by
  rw [g.lost_value geo,g.lost_value geo];simp only [Term.eval,Geometry.slotWidth,Term.plus,Bin.eval,geo.digits,StableFilter.cell,location,Nat.zero_mul,Nat.add_zero];omega

theorem next_address {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (i u j : Term d) (h : ℕ):
    (g.partial i (.constant 1) u j).eval v+h*g.tile.eval v=(g.partial i (.constant (h+1)) u j).eval v:=by
  rw [g.partial_value geo,g.partial_value geo]
  simp only [Geometry.tile,Geometry.spanTerm,Geometry.slotWidth,Term.plus,Term.eval,Bin.eval,Term.times_value,geo.width,
    geo.digits,StableFilter.cell,location,windowAt,storedAt,span]
  ring

theorem label_selected {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (db : Banks g v s F w src mem)
    (i j : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w) (jj:j.eval v<addressWidth m+1) :
    (g.labelBit i j).Yields v mem (g.afterEdges.eval v) ((stageOf ((generate w (postorder s))[i.eval v]?)).elim false
        (fun h=>StableFilter.packed (dropList s w (i.eval v)) h (j.eval v))):=by
  rw [←measured_stage ((generate w (postorder s))[i.eval v]?) (g.width.eval v) geo.width]
  apply choice_reads
  · intro h hh;exact slot_mark g geo db i row h (hh.trans_eq geo.width)
  · intro h hh;rw [label_address g geo]
    exact lost_field g geo db i (.constant h) j row (hh.trans_eq geo.width) jj

theorem next_selected {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (db : Banks g v s F w src mem)
    (i u j : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w) (slot:u.eval v<w) (jj:j.eval v<addressWidth m+1) :
    (g.nextBit i u j).Yields v mem (g.afterEdges.eval v) ((stageOf ((generate w (postorder s))[i.eval v]?)).elim false
        (fun h=>StableFilter.packed (afterDrop s w (i.eval v) (h+1)) (u.eval v) (j.eval v))):=by
  rw [←measured_stage ((generate w (postorder s))[i.eval v]?) (g.width.eval v) geo.width]
  apply choice_reads
  · intro h hh;exact slot_mark g geo db i row h (hh.trans_eq geo.width)
  · intro h hh;rw [next_address g geo]
    exact partial_field g geo db i (.constant (h+1)) u j row (hh.trans_eq geo.width) slot jj

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.next_selected
