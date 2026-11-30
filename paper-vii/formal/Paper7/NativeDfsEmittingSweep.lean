import Paper7.NativeDfsMaskedExport

/-! The advancing cursor and the canonical address emitter execute on
one persistent bank. Bank agreements cover the initialization flag
and every cell that a subsequent transition can read. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime
open Bank Micro Hardware NativeDfsControl NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public NativeBinary
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open PermissionExposedPairStream CircuitLanguages.Preparation

def sweep:Family 5:=.seq program exporter
def store (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ):ℤ→Bool:=
  iterateRows (sweep.rows (env_ tag d n m)) Seed.blank i
def next (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ):ℤ→Bool:=
  rows 0 (store tag d n m i) (program.rows (env_ tag d n m))

theorem older (v:Fin 5→ℕ) (m:ℤ→Bool) (j:ℕ) (hj:j<baseT.eval v):
    rows 0 m (exporter.rows v) j=m j:=by
  let mid:=rows 0 m (grid.rows v);let n:Term 5:=(Term.constant 2).times (width boundT script)
  have range_:baseT.eval v≤endT.eval v:=Nat.le_add_right _ _
  have out:=ResidueSlices.painted n endT ((rawBit script boundT).compile endT.up) v mid (by
    intro i _;have h:=(rawBit script boundT).compiled endT.up (extend v i) mid;simpa only [Term.lifted] using h.1)
  have prior:=(power_grid baseT boundT v m).2
  simpa only [exporter,Family.rows,rows_append] using (out.2 j (hj.trans_le range_)).trans (prior j hj)

theorem congr_row (tag:Fin E→Class ar) (d:Fin ar) (n m:ℕ) (x y:ℤ→Bool)
    (agree:∀j:ℕ,j≤size (rad_ tag d n m)→x j=y j) (j:ℕ) (hj:j≤size (rad_ tag d n m)):
    let v:=env_ tag d n m
    rows 0 x (program.rows v) j=rows 0 y (program.rows v) j:=by
  let q:=rad_ tag d n m;let C:=size q
  have tail:readAt C x=readAt C y:=by
    funext i;apply propext;change (i<C ∧ x i=true)↔(i<C ∧ y i=true)
    apply and_congr_right;intro hi;rw [agree i hi.le]
  apply Bool.eq_iff_iff.mpr
  have lhs:=row tag d n m j x hj;have rhs:=row tag d n m j y hj
  apply lhs.trans;apply Iff.trans _ rhs.symm
  change (j=C ∨ if x C=true then transition q _ (readAt C x) j else _)↔
    (j=C ∨ if y C=true then transition q _ (readAt C y) j else _)
  rw [agree C le_rfl,tail]

theorem same (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ):
    ∀j:ℕ,j≤size (rad_ tag d n m)→store tag d n m i j=memory tag d n m i j:=by
  induction i with
  | zero=>intro j _;rfl
  | succ i ih=>
    intro j hj;let v:=env_ tag d n m
    have bound:baseT.eval v=size (rad_ tag d n m)+1:=congrArg (·+1) (N_eq ..)
    have low:=older v (next tag d n m i) j (bound.symm ▸ Nat.lt_succ_of_le hj)
    change rows 0 (store tag d n m i) ((.seq program exporter:Family 5).rows v) j=_
    rw [Family.rows,rows_append];exact low.trans (congr_row tag d n m _ _ ih j hj)

theorem emitted (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ) (s:Slot) (ss:List Slot)
    (state:(stackStep (staticWeights tag d n))^[i] (pushRoot n m)=s::ss) (finish:ss.length=(staticWeights tag d n).length):
    let v:=env_ tag d n m;let ram:=next tag d n m i;let mid:=rows 0 ram (grid.rows v)
    let ps:=pairs script (boundT.eval v) mid (endT.eval v) v
    ∃x:Original.Screened (symbols (labels tag) d) d.val n m,x.val.val=(digits ss).reverse ∧
      selected ps=addressFile (labels tag) d (Original.address (symbols (labels tag) d) x.val) (n+1).size ∧
      view (store tag d n m (i+1)) (endT.eval v) (raw ps).length=raw ps:=by
  let v:=env_ tag d n m;let ram:=next tag d n m i
  have canon:=(prepared tag d n m i).2;rw [state] at canon
  have rep:Represents (rad_ tag d n m) (staticWeights tag d n) (s::ss) ram:=by
    intro j h;rw [show ram j=memory tag d n m (i+1) j from congr_row tag d n m _ _ (same tag d n m i) j h.le];exact canon j h
  have data:=stored tag d n m i s ss ram state finish rep
  obtain ⟨x,list,bytes,materialized⟩:=data
  refine ⟨x,list,bytes,?_⟩
  change view (rows 0 (store tag d n m i) ((.seq program exporter:Family 5).rows v)) _ _=_
  rw [Family.rows,rows_append];exact materialized

end Paper7.NativeDfsBudget.Masked.Runtime
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.emitted
