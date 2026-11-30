import Paper7.DNNFOriginalPublicFileGates

/-! The size header and final root carry their original self-delimiting
and little-endian encodings. The extra width at g+1 is computed from
the real numeral bank, including exact powers of two. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan Origins.Operand

theorem next_width (g j : ℕ):(decide (j<addressWidth g)||g.testBit j)=decide (j<addressWidth (g+1)):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,show ∀n,addressWidth n=Nat.clog 2 n from fun _=>rfl,Nat.lt_clog_iff_pow_lt (b:=2) (by decide)]
  constructor
  · rintro (h|h)
    · omega
    · have :=Nat.ge_two_pow_of_testBit h;omega
  · intro h
    by_cases e:2^j=g
    · right;rw [←e];exact Nat.testBit_two_pow_self
    · left;omega

def sizeBit (p : Ports (Term d)) (j : Term d):Formula d:=known p j (total p)
def sizeWidth (p : Ports (Term d)) (j : Term d):Formula d:=.binary (· || ·) (widthField p (total p) j) (sizeBit p j)
def blankPair : OpPair d:=(.fixed false,.fixed false)
def headPair (p : Ports (Term d)) (j : Term d):Section→OpPair d
  | .first=>(sizeWidth p j,.fixed true)
  | .second=>(less j (.constant 1),.fixed false)
  | .names=>(sizeWidth p j,sizeBit p j)
  | _=>blankPair
def tailPair (p : Ports (Term d)) (j : Term d):Section→OpPair d
  | .first=>(widthField p (total p) j,known p j (rootOp p))
  | _=>blankPair

theorem head_pair {p : Ports (Term d)} {v : Fin d→ℕ} {c : Term d} {D : DAG V g}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem) (j : Term d) (s : Section) (low:j.eval v<p.bound.eval v):
    PairYields (headPair p j s) v mem ((cutLimit p c).eval v) ((heading g s).pair (j.eval v)):=by
  have B:=X.toGateMemory
  have cnt:=total_count B
  have size:g<p.bound.eval v:=B.size
  have b:=enlarge _ (number_read B j (total p) low (by rw [cnt];omega)) (cut_room X)
  have w:=enlarge _ (width_value B (total p) j cnt.le low) (cut_room X)
  rw [cnt] at b w
  have plus:=binary_results (· || ·) _ _ w b
  change (sizeWidth p j).Yields _ _ _ (decide (j.eval v<addressWidth g)||g.testBit (j.eval v)) at plus
  rw [next_width] at plus
  have one_:=less_correct j (.constant 1) v mem ((cutLimit p c).eval v)
  have zero:=fixed_yields false v mem ((cutLimit p c).eval v)
  have yes:=fixed_yields true v mem ((cutLimit p c).eval v)
  cases s with
  | first=>simpa only [PairYields,headPair,heading,Chunk.pair,Bool.and_true] using And.intro plus yes
  | second=>simpa only [PairYields,headPair,heading,one,Chunk.pair,Bool.and_true] using And.intro one_ zero
  | names=>simpa only [PairYields,headPair,heading,Chunk.pair,Bool.and_true] using And.intro plus b
  | flag | left | right=>exact ⟨zero,zero⟩

theorem tail_pair {p : Ports (Term d)} {v : Fin d→ℕ} {c : Term d} {D : DAG V g}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem) (j : Term d) (s : Section) (low:j.eval v<p.bound.eval v):
    PairYields (tailPair p j s) v mem ((cutLimit p c).eval v) ((ending g D.root.val s).pair (j.eval v)):=by
  have B:=X.toGateMemory
  have root:(rootOp p).eval v=D.root.val:=by
    rw [B.root];simp only [rootOp,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,rootNumber,Ports.values,Ports.map]
  have size:g<p.bound.eval v:=B.size
  have b:=enlarge _ (number_read B j (rootOp p) low (by rw [root];have :=D.root.isLt;omega)) (cut_room X)
  have w:=enlarge _ (width_value B (total p) j (total_count B).le low) (cut_room X)
  rw [root] at b;rw [total_count B] at w
  have zero:=fixed_yields false v mem ((cutLimit p c).eval v)
  cases s with
  | first=>simpa only [PairYields,tailPair,ending,Chunk.pair,Bool.and_true] using And.intro w b
  | second | names | flag | left | right=>exact ⟨zero,zero⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.head_pair
