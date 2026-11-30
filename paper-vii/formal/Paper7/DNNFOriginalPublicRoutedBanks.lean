import Paper7.DNNFOriginalPublicSelectionGrid
import Paper7.DNNFOriginalPublicChosenBags

/-! The two source-bank sweeps preserve the original bytes and
descriptors. At every normalized row they write two contiguous banks,
each with the original number of slots and original name width. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins

def rowBank (b w a i : ℕ):=b+i*(w*(a+1))
def Side.coordinates (side : Side) (s : Shape (Fin m)) (w i : ℕ):=
  chosenNames s (side.ordinal ((generate w (postorder s))[i]?))

theorem swept {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (good : Proper s F w)
    (data : Complete g v s F w src orig) (old : ℤ→Bool) (keep : agree (g.output.eval v) orig old)
    (b : Term d) (side : Side) (fresh:g.output.eval v≤b.eval v) :
    let out:=rows 0 old ((g.bankSweep b side).rows v)
    agree (b.eval v) out old ∧ ∀i<Operand.rowCount (postorder s).length w,
      StableFilter.BankAt out (rowBank (b.eval v) w (addressWidth m) i) w (side.coordinates s w i):=by
  let grid:=g.bankGrid b
  let value (i h j : ℕ):=StableFilter.packed (side.coordinates s w i) h j
  obtain ⟨count_,width_,digits,stop_⟩:=g.grid_values geo b
  have all_:=Cuboid.independent grid (g.gridBody side) v (g.gridEnd b) old value stop_.le (by
    intro mem prior i hi u hu j hj
    have same:agree (g.output.eval v) orig mem:=fun k hk=>(keep k hk).trans (prior k (hk.trans_le fresh))
    have room:g.output.eval v≤Cuboid.index (grid.base.eval v) (grid.levels.eval v) (grid.width.eval v) i u j:=
      fresh.trans (by change b.eval v≤b.eval v+_+_+_;omega)
    exact grid_result g geo good data i u j side _ room mem same (hi.trans_eq count_) (hu.trans_eq width_) (hj.trans_eq digits))
  refine ⟨all_.2,?_⟩
  intro i hi u hu j hj
  have got:=all_.1 i (hi.trans_eq count_.symm) u (hu.trans_eq width_.symm) j (hj.trans_eq digits.symm)
  have loc:Cuboid.index (grid.base.eval v) (grid.levels.eval v) (grid.width.eval v) i u j=
      StableFilter.cell (rowBank (b.eval v) w (addressWidth m) i) (addressWidth m) u j:=by
    rw [show grid.levels.eval v=w from width_,show grid.width.eval v=addressWidth m+1 from digits];rfl
  rw [loc] at got
  exact got

def Geometry.parents (g : Geometry d):=g.gridEnd g.output
def Geometry.afterBanks (g : Geometry d):=g.gridEnd g.parents
def Geometry.routeBanks (g : Geometry d):=Family.seq (g.bankSweep g.output .child) (g.bankSweep g.parents .parent)

theorem bank_fits (g : Geometry d) (geo : Exact g v s F w) (b : Term d) (i u j : ℕ)
    (row:i<Operand.rowCount (postorder s).length w) (slot:u<w) (bit:j<g.digits.eval v+1):
    StableFilter.cell (rowBank (b.eval v) w (g.digits.eval v) i) (g.digits.eval v) u j<(g.gridEnd b).eval v:=by
  have bd:=Cuboid.inside (b.eval v) (Operand.rowCount (postorder s).length w) w (g.digits.eval v+1) i u j row slot bit
  change Cuboid.index (b.eval v) w (g.digits.eval v+1) i u j<_ 
  simp only [Geometry.gridEnd,Geometry.rowTotal,Geometry.slotWidth,Term.plus,Term.eval,Bin.eval,Term.times_value,geo.events,geo.width]
  exact bd

theorem routed {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (good : Proper s F w)
    (data : Complete g v s F w src orig):
    let out:=rows 0 orig (g.routeBanks.rows v)
    agree (g.output.eval v) out orig ∧ ∀i<Operand.rowCount (postorder s).length w,
      StableFilter.BankAt out (rowBank (g.output.eval v) w (addressWidth m) i) w (Side.child.coordinates s w i) ∧
      StableFilter.BankAt out (rowBank (g.parents.eval v) w (addressWidth m) i) w (Side.parent.coordinates s w i):=by
  let mid:=rows 0 orig ((g.bankSweep g.output .child).rows v)
  obtain ⟨keep,child⟩:=swept g geo good data orig (fun _ _=>rfl) g.output .child le_rfl
  have room:g.output.eval v≤g.parents.eval v:=Nat.le_add_right .. 
  obtain ⟨pres,parent⟩:=swept g geo good data mid (fun k h=>(keep k h).symm) g.parents .parent room
  simp only [Geometry.routeBanks,Family.rows,Flat.rows_append]
  refine ⟨fun k h=>(pres k (h.trans_le room)).trans (keep k h),?_⟩
  intro i hi
  refine ⟨?_,parent i hi⟩
  intro u hu j hj
  apply (pres _ ?_).trans (child i hi u hu j hj)
  change _<(g.gridEnd g.output).eval v
  rw [←geo.digits] at hj ⊢
  exact bank_fits g geo g.output i u j hi hu hj

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.routed
