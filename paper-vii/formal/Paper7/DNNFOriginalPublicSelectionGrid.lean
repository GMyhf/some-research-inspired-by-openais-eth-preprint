import Paper7.DNNFOriginalPublicSelectedFields

/-! One rectangular sweep emits a whole child or parent coordinate
bank for every normalized row. Both addresses depend on the physical
row and slot, and the data-dependent ordinal remains a real RAM read. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins

def Geometry.rowTotal (g : Geometry d):=(g.events.plus (.constant 1)).times (g.width.plus (.constant 2))
def Geometry.rowWidth (g : Geometry d):=(g.events.plus g.width).plus (.constant 1)
def Geometry.rowStride (g : Geometry d):=(Term.constant 7).times g.rowWidth
def Geometry.slotWidth (g : Geometry d):=g.digits.plus (.constant 1)
def Geometry.bankGrid (g : Geometry d) (b : Term d) : Cuboid.Grid d:=⟨b,g.rowTotal,g.width,g.slotWidth⟩
def Geometry.gridEnd (g : Geometry d) (b : Term d):=b.plus (g.rowTotal.times (g.width.times g.slotWidth))

def Geometry.gridMark (g : Geometry d) (side : Side):=
  let src:=g.desc (.constant 0) side.pin (.constant 0)
  src.up.up.up.plus ((Cuboid.tick d).times g.rowStride.up.up.up)
def Geometry.gridData (g : Geometry d):=
  let src:=g.originalSlot (.constant 0) (.constant 0) (.constant 0)
  (src.up.up.up.plus ((Cuboid.level d).times g.slotWidth.up.up.up)).plus (Cuboid.column d)
def Geometry.gridBody (g : Geometry d) (side : Side):=
  choice g.bags.up.up.up (g.gridMark side) g.gridData g.stride.up.up.up

def Geometry.bankSweep (g : Geometry d) (b : Term d) (side : Side):=
  (Cuboid.table (g.bankGrid b) (g.gridBody side)).compile (g.gridEnd b)

theorem Geometry.grid_values {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w) (b : Term d) :
    let p:=g.bankGrid b
    p.times.eval v=Operand.rowCount (postorder s).length w ∧ p.levels.eval v=w ∧ p.width.eval v=addressWidth m+1 ∧
      Cuboid.stop p v=(g.gridEnd b).eval v:=by
  simp only [Geometry.bankGrid,Geometry.rowTotal,Geometry.slotWidth,Geometry.gridEnd,Cuboid.stop,Term.times_value,
    Term.plus,Term.eval,Bin.eval,geo.events,geo.width,geo.digits,Operand.rowCount,and_self]

theorem Geometry.mark_address (g : Geometry d) (v : Fin d→ℕ) (i u j : ℕ) (side : Side) :
    (g.gridMark side).eval (Cuboid.env v i u j)=(g.desc (.constant i) side.pin (.constant 0)).eval v:=by
  obtain ⟨i_,_,_⟩:=Cuboid.selections v i u j
  simp only [Geometry.gridMark,Term.plus,Term.eval,Bin.eval,Term.times_value,Cuboid.raised,i_,Geometry.rowStride,
    Geometry.rowWidth,Geometry.desc,Nat.zero_mul,Nat.add_zero];omega

theorem Geometry.data_address (g : Geometry d) (v : Fin d→ℕ) (i u j : ℕ) :
    g.gridData.eval (Cuboid.env v i u j)=(g.originalSlot (.constant 0) (.constant u) (.constant j)).eval v:=by
  obtain ⟨_,u_,j_⟩:=Cuboid.selections v i u j
  simp only [Geometry.gridData,Term.plus,Term.eval,Bin.eval,Term.times_value,Cuboid.raised,u_,j_,
    Geometry.originalSlot,Geometry.slotWidth,Nat.zero_mul,Nat.add_zero]

theorem grid_result {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (good : Proper s F w)
    (state : Complete g v s F w old out) (i u j : ℕ) (side : Side) (dst : ℕ) (room:g.output.eval v≤dst)
    (mem : ℤ→Bool) (keep:agree (g.output.eval v) out mem)
    (ri:i<Operand.rowCount (postorder s).length w) (slot:u<w) (digit:j<addressWidth m+1) :
    let key:=side.ordinal ((generate w (postorder s))[i]?)
    (g.gridBody side).Yields (Cuboid.env v i u j) mem dst (StableFilter.packed (chosenNames s key) u j):=by
  dsimp only
  rw [chosen_pin,←geo.bags,←Cuboid.raised g.bags v i u j]
  apply choice_reads
  · intro k hk
    rw [Cuboid.raised] at hk
    rw [g.mark_address]
    have seen:=stored_marker g state geo (.constant i) ri side ⟨k,hk.trans_eq geo.bags⟩
    exact ⟨seen.1.trans_le room,(keep _ seen.1).symm.trans seen.2⟩
  · intro k hk
    rw [Cuboid.raised] at hk
    rw [g.data_address,Cuboid.raised,g.displaced_slot geo]
    have seen:=stored_name g state geo good ⟨k,hk.trans_eq geo.bags⟩ ⟨u,slot⟩ ⟨j,digit⟩
    exact ⟨seen.1.trans_le room,(keep _ seen.1).symm.trans seen.2⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.grid_result
