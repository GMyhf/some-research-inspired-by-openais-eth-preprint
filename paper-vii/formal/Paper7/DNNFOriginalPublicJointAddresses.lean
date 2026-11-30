import Paper7.DNNFOriginalPublicJointBank
import Paper7.DNNFOriginalPublicRawNames

/-! Public counter expressions address each operand pin and each
original local table entry on the common tape. Numerals measuring a
variable-universe endpoint never enter these address computations. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagSource.LocalTables SourceTape.BagScan Origins

def Geometry.rawLength (g : Geometry d):=(g.size.minus g.digits).minus g.width

def Geometry.originalSlot (g : Geometry d) (k u j : Term d):=
  ((g.localAt.plus (bankAt g.rawLength g.digits g.width k)).plus (u.times (g.digits.plus (.constant 1)))).plus j

def Geometry.truthBase (g : Geometry d):=
  (g.localAt.plus (bankAt g.rawLength g.digits g.width g.bags)).plus (g.width.times (g.masks.plus g.masks))

def Geometry.originalTruth (g : Geometry d) (k r : Term d):=(g.truthBase.plus (k.times g.masks)).plus r

def Geometry.desc (g : Geometry d) (i : Term d) (pin : Operand.Pin) (j : Term d):=
  let W:=(g.events.plus g.width).plus (.constant 1)
  let level:=Term.constant (Operand.slot pin).val
  (((Memory.limit g.pre g.events).plus (i.times ((Term.constant 7).times W))).plus (level.times W)).plus j

theorem Geometry.raw_length (g : Geometry d) (geo:Exact g v s F w):g.rawLength.eval v=inputLength s F:=by
  have size_:=geo.size.trans (size_eq ..)
  change g.size.eval v-g.digits.eval v-g.width.eval v=_
  rw [size_,geo.digits,geo.width];omega

theorem Geometry.slot_value {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w) (k u j : Term d) :
    (g.originalSlot k u j).eval v=g.localAt.eval v+StableFilter.cell (bankPos s F w (k.eval v)) (addressWidth m) (u.eval v) (j.eval v):=by
  simp only [Geometry.originalSlot,Term.plus,Term.eval,Bin.eval,Term.times_value,bank_address,g.raw_length geo,
    geo.digits,geo.width,StableFilter.cell,bankPos,location,Nat.add_assoc]

theorem Geometry.truth_value (g : Geometry d) (geo:Exact g v s F w) (k r : Term d) :
    (g.originalTruth k r).eval v=g.localAt.eval v+outAddr s F w (k.eval v) (r.eval v):=by
  simp only [Geometry.originalTruth,Geometry.truthBase,Term.plus,Term.eval,Bin.eval,Term.times_value,bank_address,
    g.raw_length geo,geo.digits,geo.width,geo.bags,geo.masks,outAddr,tableStart,basis,ClauseScan.tableBase,Nat.add_assoc]

theorem Geometry.desc_value (g : Geometry d) (geo:Exact g v s F w) (i : Term d) (pin : Operand.Pin) (j : Term d) :
    (g.desc i pin j).eval v=Operand.address (g.pre.eval v) (postorder s).length w (i.eval v) (Operand.slot pin).val (j.eval v):=by
  simp only [Geometry.desc,Term.plus,Term.eval,Bin.eval,Term.times_value,Operand.end_value,geo.events,geo.width,
    Operand.address,Operand.rowWidth,Cuboid.index]

theorem Geometry.desc_room (g : Geometry d) (geo:Exact g v s F w) (i h j : ℕ) (hi:i<Operand.rowCount (postorder s).length w)
    (hh:h<7) (hj:j<Operand.rowWidth (postorder s).length w):
    Operand.address (g.pre.eval v) (postorder s).length w i h j<g.output.eval v:=by
  have bd:=Cuboid.inside (Operand.endOf (g.pre.eval v) (postorder s).length) (Operand.rowCount (postorder s).length w)
    7 (Operand.rowWidth (postorder s).length w) i h j hi hh hj
  simp only [Geometry.output,Operand.nextSpace,Operand.tableGrid,Term.plus,Term.eval,Bin.eval,Term.times_value,Operand.end_value,
    Operand.inc,geo.events,geo.width,Operand.address,Operand.rowCount,Operand.rowWidth] at bd ⊢
  exact bd

theorem Geometry.origin_before (g : Geometry d) (v : Fin d→ℕ) : g.pre.eval v≤g.output.eval v:=by
  simp only [Geometry.output,Operand.nextSpace,Operand.tableGrid,Term.plus,Term.eval,Bin.eval,Operand.end_value,Operand.endOf]
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Geometry.desc_room
