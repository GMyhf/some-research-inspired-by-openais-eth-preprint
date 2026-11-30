import Paper7.DNNFOriginalPublicAllBankHardware

/-! Uniform expressions give each normalized row, removal stage and
coordinate digit an address in the common tape. The decoder reads
the removed-name list once per row and the partial bag at stage h+1. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins

def Geometry.zone (g : Geometry d) (i h : Term d):=
  g.afterBanks.plus (((i.times (g.width.plus (.constant 1))).plus h).times g.tile)
def Geometry.atSlot (g : Geometry d) (b u j : Term d):=(b.plus (u.times g.slotWidth)).plus j
def Geometry.lost (g : Geometry d) (i h j : Term d):=
  g.atSlot (StableFilter.outputTerm (g.zone i (.constant 0)) g.width g.digits) h j
def Geometry.partial (g : Geometry d) (i h u j : Term d):=
  let z:=g.zone i h
  g.atSlot (StableFilter.outputTerm (StableFilter.endTerm z g.width g.digits) g.width g.digits) u j
def Geometry.route (g : Geometry d) (side : Side) (i u j : Term d):=
  g.atSlot (g.bankTerm (match side with | .child=>g.output | .parent=>g.parents) i) u j

theorem Geometry.zone_value {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (i h : Term d):
    (g.zone i h).eval v=windowAt (g.afterBanks.eval v) w (addressWidth m) (i.eval v*(w+1)+h.eval v):=by
  simp only [Geometry.zone,Geometry.tile,Geometry.spanTerm,Geometry.slotWidth,Term.plus,Term.eval,Bin.eval,Term.times_value,
    geo.digits,geo.width,windowAt,span]

theorem Geometry.at_value {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (b u j : Term d):
    (g.atSlot b u j).eval v=StableFilter.cell (b.eval v) (addressWidth m) (u.eval v) (j.eval v):=by
  simp only [Geometry.atSlot,Geometry.slotWidth,Term.plus,Term.eval,Bin.eval,Term.times_value,geo.digits,StableFilter.cell,location]

theorem Geometry.lost_value {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (i h j : Term d):
    let a:=addressWidth m
    let b:=windowAt (g.afterBanks.eval v) w a (i.eval v*(w+1)+0)
    (g.lost i h j).eval v=StableFilter.cell (storedAt b w a) a (h.eval v) (j.eval v):=by
  dsimp only;rw [Geometry.lost,g.at_value geo,(StableFilter.bounds ..).2,g.zone_value geo,geo.digits,geo.width];rfl

theorem Geometry.partial_value {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (i h u j : Term d):
    let a:=addressWidth m
    let b:=windowAt (g.afterBanks.eval v) w a (i.eval v*(w+1)+h.eval v)
    (g.partial i h u j).eval v=StableFilter.cell (storedAt (b+span w a) w a) a (u.eval v) (j.eval v):=by
  dsimp only;rw [Geometry.partial,g.at_value geo,(StableFilter.bounds ..).2,(StableFilter.bounds ..).1,g.zone_value geo,geo.digits,geo.width];rfl

theorem Geometry.route_value {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (side : Side) (i u j : Term d):
    let b:=match side with | .child=>g.output | .parent=>g.parents
    (g.route side i u j).eval v=StableFilter.cell (rowBank (b.eval v) w (addressWidth m) (i.eval v)) (addressWidth m) (u.eval v) (j.eval v):=by
  dsimp only;rw [Geometry.route.eq_def,g.at_value geo]
  simp only [Geometry.bankTerm,Geometry.slotWidth,Term.plus,Term.eval,Bin.eval,Term.times_value,geo.digits,geo.width,rowBank]

theorem window_limit {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w) (i h : ℕ)
    (row:i<Operand.rowCount (postorder s).length w) (stage:h≤w) :
    windowAt (g.afterBanks.eval v) w (addressWidth m) (i*(w+1)+h+1)≤g.afterEdges.eval v:=by
  have before:=Nat.mul_le_mul_right (w+1) row
  rw [Nat.succ_mul] at before
  have fit:i*(w+1)+h+1≤Operand.rowCount (postorder s).length w*(w+1):=by omega
  have cap:=windows_sorted (g.afterBanks.eval v) w (addressWidth m) fit
  simp only [Geometry.afterEdges,Geometry.tile,Geometry.spanTerm,Geometry.slotWidth,Geometry.rowTotal,
    Term.plus,Term.eval,Bin.eval,Term.times_value,geo.digits,geo.width,geo.events]
  exact cap

theorem branch_digit (s : Shape (Fin m)) (w i : ℕ) (side : Side) : side.coordinates s w i=(Coordinates.listing (Equiv.refl _) (edgeSet side s w i)).values:=
  chosen_list s _

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.window_limit
