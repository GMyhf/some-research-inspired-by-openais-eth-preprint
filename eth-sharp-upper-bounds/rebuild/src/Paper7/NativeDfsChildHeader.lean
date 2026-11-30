import Paper7.NativeDfsChildFileMeaning

/-! Both child counts come from the terminal row of the measured
prefix tables. Their binary widths are read from the actual powers
grid. A stored dimension contributes every one of its unary tokens. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphTrial NativeGraphCounter NativeGraphFrame
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation

def vertexCount (P:Ports k) (top:Term k):PermissionBarePhysicalField.Field k:=prefixField top (numV P) (numV P)
def edgeCount (P:Ports k) (top:Term k):PermissionBarePhysicalField.Field k:=prefixField (after top (numV P)) (numH P) (numH P)
theorem child_counts (P:Ports k) (b u top:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64) (state:Counted P b u top v m C x y D G):
    Exact (vertexCount P top) v m C (childV (rowGroup x y D) (colGroup x y D) G) ∧
      Exact (edgeCount P top) v m C (childE x y (rowGroup x y D) (colGroup x y D) G):=by
  have nv:(numV P).eval v=V+B:=by change (P.dims 1).eval v+(P.dims 2).eval v=_;rw [state.ready.sizes_.2.1,state.ready.sizes_.2.2.1]
  have ne:(numH P).eval v=E+E:=by change (P.dims 0).eval v+(P.dims 0).eval v=_;rw [state.ready.sizes_.1]
  have vc:=prefix_read top (numV P) (numV P) v m C (vertices x y D G)
  have ec:=prefix_read (after top (numV P)) (numH P) (numH P) v m C (halfEdges x y D G)
  rw [nv] at vc;rw [ne,after_,nv] at ec
  have vsize:PermissionExposedCompactRank.rank (vertices x y D G) (V+B)=childV (rowGroup x y D) (colGroup x y D) G:=total_rank _ _
  have esize:PermissionExposedCompactRank.rank (halfEdges x y D G) (E+E)=childE x y (rowGroup x y D) (colGroup x y D) G:=total_rank _ _
  exact ⟨vsize ▸ vc state.vertices_ ((Nat.le_add_right ..).trans state.room) le_rfl,
    esize ▸ ec state.edges_ state.room le_rfl⟩

def unaryField (hk:p≤252) (j:Fin p) (f:PermissionBarePhysicalField.Field k):Plan k:=select_ f.test (unary hk j index)
theorem unary_field (hk:p≤252) (j:Fin p) (f:PermissionBarePhysicalField.Field k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (cap n:ℕ)
    (h:Exact f v m cap n) (small:n<U):
    text_ U m cap (unaryField hk j f) v=(List.replicate n (.parameter j:RawFamily.Token p)).flatMap (bytes hk):=by
  apply (selected_ f.test _ U m cap n v small (fun t _=>h.2 t)).trans
  simpa only [index_value] using unary_ hk j index (extend v n) m cap U (by rw [index_value];exact small.le)

def sizeField (b u:Term k) (f:PermissionBarePhysicalField.Field k) (next:Plan (k+2)):Plan k:=
  select_ f.test (chooseWidth b.up u.up index next)
theorem size_field (b u:Term k) (f:PermissionBarePhysicalField.Field k) (next:Plan (k+2)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap n:ℕ)
    (ok:Exact f v m cap n) (grid:Powers m (b.eval v) (u.eval v) cap) (small:n<u.eval v):
    text_ (u.eval v) m cap (sizeField b u f next) v=text_ (u.eval v) m cap next (extend (extend v n) n.size):=by
  apply (selected_ f.test _ (u.eval v) m cap n v small (fun t _=>ok.2 t)).trans
  have last_:=choose_width b.up u.up index next (extend v n) m cap
  simp only [Term.lifted,index_value] at last_
  exact last_ grid small
end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.child_counts
