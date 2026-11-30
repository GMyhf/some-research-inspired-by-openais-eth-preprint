import Paper7.DNNFOriginalPublicRecordSelectors

/-! A normalized leaf's actual source ordinal selects its local clause
conjunction for the requested mask. The formula reads the physical
truth table while all earlier normalized-coordinate arrays stay live. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagSource.LocalTables Origins

def localValue (s : Shape (Fin m)) (F : CNF (Fin m)) (w r k : ℕ):=
  if h:k<(paths s).length then F.all (requirement s ⟨k,h⟩ (valuation (nameList (originalBag s k)) w r)) else false

theorem checked_mask (s : Shape (Fin m)) (F : CNF (Fin m)) (w r : ℕ) (key : Option ℕ) (count : ℕ) (eq_:count=(paths s).length) :
    key.elim false (fun k=>decide (k<count) && localValue s F w r k)=key.elim false (localValue s F w r):=by
  subst count
  cases key with | none=>rfl | some k=>by_cases hit:k<(paths s).length <;> simp [localValue,hit]

theorem displaced_truth {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (r : Term d) (k : ℕ) :
    (g.originalTruth (.constant 0) r).eval v+k*g.masks.eval v=g.localAt.eval v+outAddr s F w k (r.eval v):=by
  rw [g.truth_value geo,geo.masks];simp only [Term.eval,outAddr,Nat.zero_mul,Nat.add_zero];omega

theorem local_selected {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (good : Proper s F w)
    (db : Banks g v s F w src mem) (i r : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w) (mask:r.eval v<2^w) :
    (g.allowedBit i r).Yields v mem (g.afterEdges.eval v) ((Side.child.ordinal ((generate w (postorder s))[i.eval v]?)).elim false (localValue s F w (r.eval v))):=by
  rw [←checked_mask s F w (r.eval v) (Side.child.ordinal ((generate w (postorder s))[i.eval v]?)) (g.bags.eval v) geo.bags]
  apply choice_reads
  · intro k hk
    have d_:=stored_marker g db.original geo i row .child ⟨k,hk.trans_eq geo.bags⟩
    exact ⟨d_.1.trans_le (original_before ..),d_.2⟩
  · intro k hk;rw [displaced_truth g geo]
    have h:k<(paths s).length:=hk.trans_eq geo.bags
    have d_:=stored_truth g db.original geo good ⟨k,h⟩ ⟨r.eval v,mask⟩
    exact ⟨d_.1.trans_le (original_before ..),d_.2.trans (by simp [localValue,h])⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.local_selected
