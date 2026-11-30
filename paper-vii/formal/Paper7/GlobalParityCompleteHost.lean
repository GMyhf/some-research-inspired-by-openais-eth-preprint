import Paper7.GlobalParitySignedHost
import Paper7.GlobalParityCountedDeclarations

/-! Count the actual shared verifier gates, then traverse both incidence
clones and all live permission signs on the same physical source. -/
noncomputable section
namespace Paper7.GlobalParityCompleteHost
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityGateBlocks GlobalParityClauseBlocks GlobalParityFinalIncidences GlobalParityHostTruthIdentity
open DefinitionalCNF CNFCloning PermanentEncoding HCSwitch OrdinaryPermissions
open DNNF.Explicit.PinnedFile GlobalParityPublicArcNames
open scoped Classical
def picked (d w K:ℕ) (p:Pin (Edge (loopless (d+1))) K):Names d w:=.inl (.inl (arc p))
theorem picked_slot (d w K:ℕ) (p:Pin (Edge (loopless (d+1))) K):
    (id_ d w (picked d w K p)).val=(number d (arc p)).val:=rfl
def base (d w K:ℕ) (s:Pin (Edge (loopless (d+1))) K→Bool):=GlobalParitySignedHost.raw (F d w) (id_ d w) d K (picked d w K) s
def encoded {V:Type} [Fintype V] [DecidableEq V] (A:CNF V) (names:V≃Fin t) (d K:ℕ)
    (pick_:Pin (Edge (loopless (d+1))) K→V) (s:Pin (Edge (loopless (d+1))) K→Bool):=
  indexed (GlobalParitySignedHost.raw A names d K pick_ s)
def form (d w K:ℕ) (s:Pin (Edge (loopless (d+1))) K→Bool):=encoded (F d w) (id_ d w) d K (picked d w K) s
def prepare (D K n z o:Term k) (g:Code k) (b:Blocks Cl k):ReadPlan k:=.measured (g.emit cost)
  (GlobalParitySignedHost.program D.up K.up (n.up.plus (idx k)) z.up o.up (next b))
theorem prepared {V:Type} [Fintype V] [DecidableEq V] (A:CNF V) (names:V≃Fin t)
    (D K n z o:Term k) (g:Code k) (b:Blocks Cl k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (d c:ℕ) (pick_:Pin (Edge (loopless (d+1))) c→V) (s:Pin (Edge (loopless (d+1))) c→Bool)
    (dim:D.eval v=d+1) (copy_:K.eval v=c) (size:n.eval v+(g.denote val_ v).length=t)
    (truth:b.denote (clauseValue (fun i:ℕ=>m i)) v=rename (fun j=>(names j).val) A)
    (sel:∀i,(names (pick_ i)).val=(number d (arc i)).val)
    (sign:∀i,m (GlobalParityPermissionOffsets.offset i)=s i) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (prepare D K n z o g b).bits v m=PermissionIndexedFile.write (encoded A names d c pick_ s):=by
  let h:=((g.emit cost).text v).length;let u:=extend v h
  rw [prepare,measured_bits]
  have num:(n.up.plus (idx k)).eval u=t:=by
    change n.up.eval u+(idx k).eval u=_;rw [Term.lifted,idx_val];exact (congrArg (n.eval v+·) (GlobalParityPhysicalJoin.length_ g v)).trans size
  exact GlobalParitySignedHost.original A names d c m (next b) u D.up K.up
    (n.up.plus (idx k)) z.up o.up pick_ s ((Term.lifted ..).trans dim) ((Term.lifted ..).trans copy_) num
    ((retained _ b v _).trans truth) sel sign (by simpa only [u,Term.lifted] using lo)
    (by simpa only [u,Term.lifted] using hi)
def script (D w K z o:Term k):ReadPlan k:=prepare D K (GlobalParityHostTruthFile.numInputs D w) z o
  (GlobalParityHostVerifier.program D w) (shape D w)
attribute [local irreducible] GlobalParityHostVerifier.program shape F GlobalParitySignedHost.raw encoded in
theorem written (D w K z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (d:ℕ)
    (s:Pin (Edge (loopless (d+1))) (K.eval v)→Bool) (dim:D.eval v=d+1)
    (sign:∀i,m (GlobalParityPermissionOffsets.offset i)=s i) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (script D w K z o).bits v m=PermissionIndexedFile.write (form d (w.eval v) (K.eval v) s):=by
  let q:=w.eval v
  have sz:(GlobalParityHostTruthFile.numInputs D w).eval v+((GlobalParityHostVerifier.program D w).denote val_ v).length
      =(d+1)*d+(d+1)*q+(C d q).length:=by
    rw [GlobalParityHostTruthFile.num_ D w v dim,GlobalParityHostVerifier.original D w v dim,List.length_map,GlobalParityTruthRecords.size];rfl
  have truth:=(GlobalParityHostTruthIdentity.original (fun i:ℕ=>m i) D w v dim)
  unfold script form
  exact prepared (F d (w.eval v)) (id_ d (w.eval v)) D K (GlobalParityHostTruthFile.numInputs D w) z o
    (GlobalParityHostVerifier.program D w) (shape D w) v m d (K.eval v) (picked d (w.eval v) (K.eval v)) s dim rfl sz
    truth (picked_slot d (w.eval v) (K.eval v)) sign lo hi
#print axioms written
end Paper7.GlobalParityCompleteHost
end
