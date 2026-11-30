import Paper7.DNNFOriginalPublicGatePredecessor

/-! Each variable gate reference performs an actual bounded lookup on
earlier memory. The source window can be the satisfiability vector or
a reachability column with its own public starting address. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

def jump (p : Ports (Term d)) (i from_ stride : Term d) (side : Bool):Formula d:=
  .any i (.binary (· && ·) (childMatch p.up i.up (last d) side) (.bit (from_.up.plus ((last d).times stride.up))))

def jumpValue (z : Gate V (Fin n)) (side : Bool) (f : Fin n→Bool):Bool:=
  (List.finRange n).any (fun u=>decide (childNumber z side=u.val) && f u)

theorem branch_jump (b : Bool) (kids : Bool→Fin n) (side : Bool) (f : Fin n→Bool):
    jumpValue (Gate.branch (V:=V) b kids) side f=f (kids side):=by
  simpa only [jumpValue,childNumber,Fin.ext_iff] using one_value (kids side) f

theorem enlarge (A : Formula d) {v : Fin d→ℕ} {m : ℤ→Bool} {a : Bool} {b c : ℕ}
    (h:A.Yields v m b a) (grow:b≤c):A.Yields v m c a:=⟨(A.tree v).increase grow h.1,h.2⟩

theorem jump_read {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (i from_ stride : Term d) (t : Fin g) (side : Bool) (iv:i.eval v=t.val) (dst : ℕ) (cap:(endGates p).eval v≤dst)
    (f : Fin t.val→Bool) (prev:∀u : Fin t.val,from_.eval v+u.val*stride.eval v<dst ∧ mem (from_.eval v+u.val*stride.eval v:ℕ)=f u):
    (jump p i from_ stride side).Yields v mem dst (jumpValue (D.node t) side f):=by
  apply some_fin i _ v mem dst t.val _ iv
  intro u
  have comp:=candidate_value (B.up u.val) i.up (last d) t u side ((Term.lifted ..).trans iv) (last_value ..)
  rw [end_lift] at comp
  have idx:(from_.up.plus ((last d).times stride.up)).eval (extend v u.val)=from_.eval v+u.val*stride.eval v:=by
    simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,last_value,Term.times_value]
  have value_:=prev u
  have rd:=bit_yields (from_.up.plus ((last d).times stride.up)) (extend v u.val) mem (idx ▸ value_.1) (idx ▸ value_.2)
  exact binary_results (· && ·) _ _ (enlarge _ comp cap) rd

def trueFlag (p : Ports (Term d)) (i : Term d) (c : Column):=field p i c (.constant 0)

theorem flags {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (i : Term d) (t : Fin g) (iv:i.eval v=t.val):
    (trueFlag p i .nonConstant).Yields v mem ((endGates p).eval v) (gatePins e (D.node t) .nonConstant) ∧
    (trueFlag p i .branch).Yields v mem ((endGates p).eval v) (gatePins e (D.node t) .branch) ∧
    (trueFlag p i .flag).Yields v mem ((endGates p).eval v) (gatePins e (D.node t) .flag):=by
  have low:0<p.bound.eval v:=Nat.zero_lt_of_lt B.size
  exact ⟨read_pin B i (.constant 0) t .nonConstant iv rfl low,read_pin B i (.constant 0) t .branch iv rfl low,
    read_pin B i (.constant 0) t .flag iv rfl low⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.jump_read
