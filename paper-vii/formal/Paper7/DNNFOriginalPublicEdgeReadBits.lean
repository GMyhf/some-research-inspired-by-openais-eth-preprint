import Paper7.DNNFOriginalPublicEdgeReadAddress

/-! Every addressed original and normalized field has its genuine
source value before the next record begins. Empty banks need no
artificial readable coordinate. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins

def stageOf (r : Option (Row w)):=r.bind (fun | .edge _ _ h=>some h.val | _=>none)
theorem slot_digit (r : Option (Row w)) (j : ℕ):Operand.read .slot j r=decide (stageOf r=some j):=by
  cases r with | none=>rfl | some row=>cases row <;> simp [Operand.read,Operand.digit,Operand.select,stageOf]

theorem banks_before (g : Geometry d) (v : Fin d→ℕ) : g.afterBanks.eval v≤g.afterEdges.eval v:=Nat.le_add_right ..
theorem original_before (g : Geometry d) (v : Fin d→ℕ) : g.output.eval v≤g.afterEdges.eval v:=
  ((show g.output.eval v≤g.parents.eval v from Nat.le_add_right ..).trans (show g.parents.eval v≤g.afterBanks.eval v from Nat.le_add_right ..)).trans (banks_before ..)

theorem flag_field (g : Geometry d) (geo:Exact g v s F w) (db : Banks g v s F w src mem) (i j : Term d) (pin : Operand.Pin)
    (row:i.eval v<Operand.rowCount (postorder s).length w) (digit:j.eval v<Operand.rowWidth (postorder s).length w) :
    (g.desc i pin j).eval v<g.afterEdges.eval v ∧ mem ((g.desc i pin j).eval v)=Operand.read pin (j.eval v) ((generate w (postorder s))[i.eval v]?):=by
  rw [g.desc_value geo]
  have data:=db.original.descriptor (i.eval v) row (Operand.slot pin).val (Operand.slot pin).isLt (j.eval v) digit
  rw [Operand.channel_slot] at data
  exact ⟨(g.desc_room geo _ _ _ row (Operand.slot pin).isLt digit).trans_le (original_before ..),data⟩

theorem route_field {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w) (db : Banks g v s F w src mem)
    (side : Side) (i u j : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w) (slot:u.eval v<w) (digit:j.eval v<addressWidth m+1):
    (g.route side i u j).eval v<g.afterEdges.eval v ∧ mem ((g.route side i u j).eval v)=StableFilter.packed (side.coordinates s w (i.eval v)) (u.eval v) (j.eval v):=by
  let c:=rowBank (g.output.eval v) w (addressWidth m) (i.eval v)
  let p:=rowBank (g.parents.eval v) w (addressWidth m) (i.eval v)
  have first:=bank_end g geo g.output (i.eval v) row
  have second:=bank_end g geo g.parents (i.eval v) row
  have le:g.parents.eval v≤g.afterBanks.eval v:=Nat.le_add_right ..
  have one:=StableFilter.data_before (b:=c) slot digit
  have two:=StableFilter.data_before (b:=p) slot digit
  obtain ⟨x,y⟩:=db.coordinates (i.eval v) row
  rw [g.route_value geo]
  cases side with
  | child=>exact ⟨one.trans_le ((first.trans le).trans (banks_before ..)),x _ slot _ digit⟩
  | parent=>exact ⟨two.trans_le (second.trans (banks_before ..)),y _ slot _ digit⟩

theorem lost_field {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w) (db : Banks g v s F w src mem)
    (i h j : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w) (stage:h.eval v<w) (digit:j.eval v<addressWidth m+1):
    (g.lost i h j).eval v<g.afterEdges.eval v ∧ mem ((g.lost i h j).eval v)=StableFilter.packed (dropList s w (i.eval v)) (h.eval v) (j.eval v):=by
  let a:=addressWidth m
  let z:=windowAt (g.afterBanks.eval v) w a (i.eval v*(w+1)+0)
  have data:=(db.stages (i.eval v) row 0 (Nat.zero_le _)).1
  have limit_:=window_limit g geo (i.eval v) 0 row (Nat.zero_le _)
  rw [next_window] at limit_
  have end_:location (storedAt z w a) a w≤g.afterEdges.eval v:=(span_end z w a).le.trans ((Nat.le_add_right ..).trans limit_)
  rw [g.lost_value geo]
  exact ⟨(StableFilter.data_before stage digit).trans_le end_,data _ stage _ digit⟩

theorem partial_field {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w) (db : Banks g v s F w src mem)
    (i h u j : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w) (stage:h.eval v≤w)
    (slot:u.eval v<w) (digit:j.eval v<addressWidth m+1) :
    (g.partial i h u j).eval v<g.afterEdges.eval v ∧ mem ((g.partial i h u j).eval v)=StableFilter.packed (afterDrop s w (i.eval v) (h.eval v)) (u.eval v) (j.eval v):=by
  let a:=addressWidth m
  let z:=windowAt (g.afterBanks.eval v) w a (i.eval v*(w+1)+h.eval v)
  have data:=(db.stages (i.eval v) row (h.eval v) stage).2
  have limit_:=window_limit g geo (i.eval v) (h.eval v) row stage
  rw [next_window] at limit_
  have end_:location (storedAt (z+span w a) w a) a w≤g.afterEdges.eval v:=(span_end (z+span w a) w a).le.trans limit_
  rw [g.partial_value geo]
  exact ⟨(StableFilter.data_before slot digit).trans_le end_,data _ slot _ digit⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.partial_field
