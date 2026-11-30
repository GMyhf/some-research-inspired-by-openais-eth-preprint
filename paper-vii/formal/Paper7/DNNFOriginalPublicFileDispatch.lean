import Paper7.DNNFOriginalPublicFileEnds

/-! Each position of the physical compacting writer belongs to the size
header, a predecessor-indexed gate row, or the final root. The dispatch
only reads the selected section; padding never accesses a gate past g. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan Origins.Operand

def atLane (b : PairBit) (z : ℕ):Bool:=if z=0 then b.1 else b.2
def pick (F : OpPair d) (z : Term d):Formula d:=whenEq z zero F.1 F.2
theorem pick_value (F : OpPair d) (z : Term d) {pair : PairBit} (ok:PairYields F v mem b pair):
    (pick F z).Yields v mem b (atLane pair (z.eval v)):=lift_eq z zero _ _ ok.1 ok.2

def rowWire (p : Ports (Term d)) (c av t j z : Term d) (s : Section):Formula d:=
  whenEq t zero (pick (headPair p j s) z) (whenLT (total p) t (pick (tailPair p j s) z)
    (pick (gatePair p c av (t.minus (.constant 1)) j s) z))

theorem row_wire {p : Ports (Term d)} {v : Fin d→ℕ} {c av : Term d} {D : DAG (V⊕W) g}
    {e : V≃Fin m} {f : W≃Fin n} (X:Partition (p.values v) (c.eval v) m mode (joined e f) D mem)
    (t j z : Term d) (s : Section) (low:j.eval v<p.bound.eval v) (aw:av.eval v=addressWidth m):
    (rowWire p c av t j z s).Yields v mem ((cutLimit p c).eval v)
      (atLane ((rowsAt e (OrdinaryFile.Writer.selected mode D) (t.eval v) s).pair (j.eval v)) (z.eval v)):=by
  have count:=total_count X.toGateMemory
  apply branch_yields
  · intro h;change t.eval v=0 at h
    rw [rowsAt,if_pos h];exact pick_value _ _ (head_pair X j s low)
  · intro nz;change t.eval v≠0 at nz
    rw [rowsAt,if_neg nz]
    apply branch_yields
    · intro h;change (total p).eval v+1-t.eval v=0 at h
      rw [count] at h
      rw [dif_neg (show ¬t.eval v-1<g by omega)]
      have same:(OrdinaryFile.Writer.selected mode D).root=D.root:=by cases mode <;> rfl
      rw [same];exact pick_value _ _ (tail_pair X j s low)
    · intro h;change (total p).eval v+1-t.eval v≠0 at h
      rw [count] at h
      have ht:t.eval v-1<g:=by omega
      rw [dif_pos ht];exact pick_value _ _ (gate_pair X _ j ⟨_,ht⟩ s rfl low aw)

def slot (K : ℕ) (f : Section→Chunk):List Section→ℕ→PairBit
  | [],_ => (false,false)
  | s::ss,j => if j<K then (f s).pair j else slot K f ss (j-K)

def readSlot (p : Ports (Term d)) (c av t z : Term d):List Section→Term d→Formula d
  | [],_ => .fixed false
  | s::ss,j => whenLT j p.bound (rowWire p c av t j z s) (readSlot p c av t z ss (j.minus p.bound))

theorem read_slot {p : Ports (Term d)} {v : Fin d→ℕ} {c av : Term d} {D : DAG (V⊕W) g}
    {e : V≃Fin m} {f : W≃Fin n} (X:Partition (p.values v) (c.eval v) m mode (joined e f) D mem)
    (t z : Term d) (ss : List Section) (j : Term d) (aw:av.eval v=addressWidth m):
    (readSlot p c av t z ss j).Yields v mem ((cutLimit p c).eval v)
      (atLane (slot (p.bound.eval v) (rowsAt e (OrdinaryFile.Writer.selected mode D) (t.eval v)) ss (j.eval v)) (z.eval v)):=by
  induction ss generalizing j with
  | nil=>simpa only [readSlot,slot,atLane,ite_self] using fixed_yields false v mem ((cutLimit p c).eval v)
  | cons s ss ih=>
    apply branch_yields
    · intro h;change j.eval v+1-p.bound.eval v=0 at h
      have hj:j.eval v<p.bound.eval v:=by omega
      rw [slot,if_pos hj];exact row_wire X t j z s hj aw
    · intro h;change j.eval v+1-p.bound.eval v≠0 at h
      rw [slot,if_neg (show ¬j.eval v<p.bound.eval v by omega)]
      exact ih (j.minus p.bound)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.read_slot
