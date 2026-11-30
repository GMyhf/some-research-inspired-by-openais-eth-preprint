import Paper7.GlobalParityPinOrderFile
import Paper7.GlobalParityHostTruthIdentity
import Paper7.GlobalParityFirstCloneFile
import Paper7.GlobalParityFinalIncidences

/-! One source traversal produces the first chronological clone, all
true permission blocks, and the complete economical clone file. The
header counts are measured on the same public records as the output. -/
noncomputable section
namespace Paper7.GlobalParitySignedHost
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityFinalIncidences DNNF.Explicit.PinnedFile
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityChronologicalNames OrdinaryPermissions
open GlobalParityPublicArcNames GlobalParityPermissionNumbers PermanentEncoding HCSwitch
open scoped Classical
def stage (D K n h z o:Term k) (p:Blocks Cl k):ReadPlan k:=
  emit (.append (GlobalParityFirstCloneFile.form n h p) (GlobalParityPinPlanes.plane D K (n.plus h))) z o
def program (D K n z o:Term k) (p:Blocks Cl k):ReadPlan k:=.measured (total_ p)
  (stage D.up K.up n.up (idx k) z.up o.up (next p))
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V) (names:V≃Fin t) (d K:ℕ)
def marked (pick:Pin (Edge (loopless (d+1))) K→V) (q:Pin (Edge (loopless (d+1))) K):Clone F:=root F (pick q)
def raw (pick:Pin (Edge (loopless (d+1))) K→V) (s:Pin (Edge (loopless (d+1))) K→Bool):=
  GlobalParityOrderedPermissions.body (ids d K) (GlobalParityCloneOrders.formula F (firstOrder F names)) (marked F d K pick) wanted s
theorem stage_ (m:ℤ→Bool) (p:Blocks Cl k) (v:Fin k→ℕ) (D Kt n h z o:Term k)
    (pick:Pin (Edge (loopless (d+1))) K→V) (s:Pin (Edge (loopless (d+1))) K→Bool)
    (D_:D.eval v=d+1) (K_:Kt.eval v=K) (N:n.eval v=t) (H:h.eval v=total F)
    (raw_:p.denote (clauseValue (fun j:ℕ=>m j)) v=rename (fun x=>(names x).val) F)
    (selected:∀i,(names (pick i)).val=(number d (arc i)).val)
    (sign:∀i,m (GlobalParityPermissionOffsets.offset i)=s i) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (stage D Kt n h z o p).bits v m=PermissionIndexedFile.write (indexed (raw F names d K pick s)):=by
  let a:=fun j:ℕ=>m j;let u:=first_ F names;let w:=whole u d K
  have eqRoot (i):(u (marked F d K pick i)).val=(number d (arc i)).val:=(root_id F names (pick i)).trans (selected i)
  apply complete _ z o v m (raw F names d K pick s) (fun x=>(w x).val) (Fin.val_injective.comp w.injective) _ lo hi
  rw [Blocks.denote,GlobalParityFirstCloneFile.original F names a v p n h N H raw_,GlobalParityPinPlanes.cells_]
  have mass:(n.plus h).eval v=t+total F:=by change n.eval v+h.eval v=_;rw [N,H]
  rw [D_,K_,mass,←GlobalParityPinOrderFile.actual u d K (marked F d K pick) s a eqRoot sign]
  let A:=GlobalParityCloneOrders.formula F (firstOrder F names)
  let B:=GlobalParityOrderedPermissions.flatten_ (ids d K) (fun i=>gates (marked F d K pick i) i (wanted i) (s i))
  change rename (fun x=>(u x).val) A++rename (fun x=>(w x).val) B=rename (fun x=>(w x).val) (rename Sum.inl A++B)
  rw [show rename (fun x=>(w x).val) (rename Sum.inl A++B)=rename (fun x=>(w x).val) (rename Sum.inl A)++rename (fun x=>(w x).val) B from List.map_append,
    GlobalParityHostTruthIdentity.composed];rfl
theorem original (m:ℤ→Bool) (p:Blocks Cl k) (v:Fin k→ℕ) (D Kt n z o:Term k)
    (pick:Pin (Edge (loopless (d+1))) K→V) (s:Pin (Edge (loopless (d+1))) K→Bool)
    (D_:D.eval v=d+1) (K_:Kt.eval v=K) (N:n.eval v=t)
    (base:p.denote (clauseValue (fun j:ℕ=>m j)) v=rename (fun x=>(names x).val) F)
    (selected:∀i,(names (pick i)).val=(number d (arc i)).val)
    (sign:∀i,m (GlobalParityPermissionOffsets.offset i)=s i) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (program D Kt n z o p).bits v m=PermissionIndexedFile.write (indexed (raw F names d K pick s)):=by
  let a:=fun j:ℕ=>m j;let w:=extend v (total F)
  have H:((total_ p).text v).length=total F:=by rw [mass_ a,base,renamed]
  rw [program,measured_bits,H]
  exact stage_ F names d K m (next p) w D.up Kt.up n.up (idx k) z.up o.up pick s
    ((Term.lifted ..).trans D_) ((Term.lifted ..).trans K_) ((Term.lifted ..).trans N) (idx_val ..) ((retained a p v _).trans base) selected sign
    (by simpa only [w,Term.lifted] using lo) (by simpa only [w,Term.lifted] using hi)
#print axioms original
end Paper7.GlobalParitySignedHost
end

