import Paper7.DNNFOriginalPublicFileCodec

/-! Active and value operands for every gate-file section are emitted
from the projected physical fields. Local child widths depend on the
actual gate number and the visible width is a sparse input measurement. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan Origins.Operand

abbrev OpPair (d : ℕ):=Formula d×Formula d
def PairYields (F : OpPair d) (v : Fin d→ℕ) (mem : ℤ→Bool) (dst : ℕ) (b : PairBit):Prop:=
  F.1.Yields v mem dst b.1 ∧ F.2.Yields v mem dst b.2
def less (i n : Term d):Formula d:=whenLT i n (.fixed true) (.fixed false)
theorem less_correct (i n : Term d) (v : Fin d→ℕ) (mem : ℤ→Bool) (dst : ℕ):
    (less i n).Yields v mem dst (decide (i.eval v<n.eval v)):=by
  have h:=lift_lt i n _ _ (fixed_yields true v mem dst) (fixed_yields false v mem dst)
  by_cases ok:i.eval v<n.eval v <;> simpa only [less,ok,if_true,if_false,decide_true,decide_false] using h

def gatePair (p : Ports (Term d)) (c av i j : Term d) (s : Section):OpPair d:=
  let v:=projectedBit p c i j
  let first:=less j (.constant 1)
  let both:=Formula.binary (· && ·)
  match s with
  | .first=>(first,v .nonConstant)
  | .second=>(both first (v .nonConstant),v .branch)
  | .names=>(both (less j av) (.binary (fun n b=>n && !b) (v .nonConstant) (v .branch)),v .name)
  | .flag=>(first,v .flag)
  | .left=>(both (widthField p i j) (both (v .nonConstant) (v .branch)),v (.child false))
  | .right=>(both (widthField p i j) (both (v .nonConstant) (v .branch)),v (.child true))

theorem gate_pair {p : Ports (Term d)} {v : Fin d→ℕ} {c av : Term d} {D : DAG (V⊕W) g}
    {e : V≃Fin m} {f : W≃Fin n} (X:Partition (p.values v) (c.eval v) m mode (joined e f) D mem)
    (i j : Term d) (t : Fin g) (s : Section) (iv:i.eval v=t.val) (low:j.eval v<p.bound.eval v) (aw:av.eval v=addressWidth m):
    PairYields (gatePair p c av i j s) v mem ((cutLimit p c).eval v)
      ((record e ((OrdinaryFile.Writer.selected mode D).node t) s).pair (j.eval v)):=by
  let G:=(OrdinaryFile.Writer.selected mode D).node t
  let dst:=(cutLimit p c).eval v
  have all_ (z : Column):=(projected_value X i j t z iv low)
  have A:=all_ .nonConstant;have B:=all_ .branch
  have first:=less_correct j (.constant 1) v mem dst
  have names:=less_correct j av v mem dst;rw [aw] at names
  have width:=enlarge _ (width_value X.toGateMemory i j (iv ▸ t.isLt.le) low) (cut_room X)
  rw [iv] at width
  have tag:∀b : Bool,(b && true)=b:=fun _=>Bool.and_true _
  cases s with
  | first=>simpa only [gatePair,record,one,Chunk.pair,tag] using And.intro first A
  | second=>exact ⟨binary_results _ _ _ first A,B⟩
  | names=>exact ⟨binary_results _ _ _ names (binary_results (fun n b=>n && !b) _ _ A B),all_ .name⟩
  | flag=>simpa only [gatePair,record,one,Chunk.pair,tag] using And.intro first (all_ .flag)
  | left=>exact ⟨binary_results _ _ _ width (binary_results _ _ _ A B),all_ (.child false)⟩
  | right=>exact ⟨binary_results _ _ _ width (binary_results _ _ _ A B),all_ (.child true)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.gate_pair
