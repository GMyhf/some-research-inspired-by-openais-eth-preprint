import Paper7.DNNFOriginalPublicProjectedValues

/-! The projected output operand is computed from the actual gate bits,
binary visible cutoff and root live mark. It agrees with every typed
field of the original projected DAG in both modes. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan Origins.Operand

def extended (p : Ports (Term d)) (i j : Term d):Column→Formula d
  | .name=>nameBit p i j | .child b=>predecessorBit p i j b | z=>trueFlag p i z

theorem extended_value {p : Ports (Term d)} {v : Fin d→ℕ} {c : Term d} {D : DAG V g}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem) (i j : Term d) (t : Fin g) (ch : Column)
    (iv:i.eval v=t.val) (low:j.eval v<p.bound.eval v):
    (extended p i j ch).Yields v mem ((cutLimit p c).eval v) (extBit e (D.node t) ch (j.eval v)):=by
  obtain ⟨x,y,z⟩:=flags X.toGateMemory i t iv
  cases ch with
  | nonConstant=>exact enlarge _ x (cut_room X)
  | branch=>exact enlarge _ y (cut_room X)
  | flag=>exact enlarge _ z (cut_room X)
  | name=>exact name_bit X i j t iv
  | child b=>exact enlarge _ (predecessor_bit X.toGateMemory i j t b iv low) (cut_room X)

def withProjection (ch : Column) (k s n b f x : Formula d):Formula d:=
  let both:=Formula.binary (· && ·)
  let either:=Formula.binary (· || ·)
  match ch with
  | .nonConstant=>both k (both n (either b s))
  | .branch=>both k b
  | .flag=>both k (either f (both n (.binary (fun l r=>!l && !r) b s)))
  | .name=>both k (both s x)
  | .child _=>both k x

theorem transformed (ch : Column) (k s n b f x : Formula d) {v : Fin d→ℕ} {mem : ℤ→Bool} {dst : ℕ}
    (h1:k.Yields v mem dst kv) (h2:s.Yields v mem dst sv) (h3:n.Yields v mem dst nv)
    (h4:b.Yields v mem dst bv) (h5:f.Yields v mem dst fv) (h6:x.Yields v mem dst xv):
    (withProjection ch k s n b f x).Yields v mem dst (transform ch kv sv nv bv fv xv):=by
  cases ch with
  | nonConstant=>exact binary_results _ _ _ h1 (binary_results _ _ _ h3 (binary_results _ _ _ h4 h2))
  | branch=>exact binary_results _ _ _ h1 h4
  | flag=>exact binary_results _ _ _ h1 (binary_results _ _ _ h5 (binary_results _ _ _ h3 (binary_results _ _ _ h4 h2)))
  | name=>exact binary_results _ _ _ h1 (binary_results _ _ _ h2 h6)
  | child=>exact binary_results _ _ _ h1 h6

def projectedBit (p : Ports (Term d)) (c i j : Term d) (ch : Column):Formula d:=
  withProjection ch (keepBit p c i) (visible p c i) (trueFlag p i .nonConstant)
    (trueFlag p i .branch) (trueFlag p i .flag) (extended p i j ch)

theorem projected_value {p : Ports (Term d)} {v : Fin d→ℕ} {c : Term d} {D : DAG (V⊕W) g}
    {e : V≃Fin m} {f : W≃Fin n} (X:Partition (p.values v) (c.eval v) m mode (joined e f) D mem)
    (i j : Term d) (t : Fin g) (ch : Column) (iv:i.eval v=t.val) (low:j.eval v<p.bound.eval v):
    (projectedBit p c i j ch).Yields v mem ((cutLimit p c).eval v)
      (extBit e ((OrdinaryFile.Writer.selected mode D).node t) ch (j.eval v)):=by
  have k:=keep_value X i t iv
  have s:=visible_value X i t iv
  obtain ⟨n,b,z⟩:=flags X.toGateMemory i t iv
  have x:=extended_value X i j t ch iv low
  have room:=cut_room X
  have out:=transformed ch _ _ _ _ _ _ k s (enlarge _ n room) (enlarge _ b room) (enlarge _ z room) x
  rw [kept_node,←variable_transform e f]
  exact out

theorem typed_ext (e : V≃Fin m) (z : Gate V (Fin n)) (q : GatePin (addressWidth m) n):
    extBit e z (Column.ofPin q) (digit q)=gatePins e z q:=by
  cases q with
  | nonConstant | branch | flag =>rfl
  | label j=>exact (name_digit e z j).symm
  | child s j=>exact (predecessor_digit e z s j).symm

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.projected_value
