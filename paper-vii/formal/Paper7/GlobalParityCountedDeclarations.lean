import Paper7.GlobalParityIndexedWrite
import Paper7.GlobalParityPhysicalJoin

/-! The entire gate-file traversal supplies the number of additional
declarations. This word is measured afresh before the header and all
literal fields are printed. -/
namespace Paper7.GlobalParityCountedDeclarations
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityGateBlocks GlobalParityClauseBlocks DNNF.Explicit.PinnedFile DefinitionalCNF
def plan (n z o:Term k) (p:Code k) (s:Blocks Cl k):ReadPlan k:=
  .measured (p.emit cost) (GlobalParityIndexedWrite.file (n.up.plus (idx _)) z.up o.up
    (GlobalParityScopedBlocks.forward moveC s Fin.castSucc))
theorem physical (n z o:Term k) (p:Code k) (s:Blocks Cl k) (v:Fin k→ℕ) (m:ℤ→Bool) (G:CNF (Fin t))
    (size:n.eval v+(p.denote val_ v).length=t) (same:s.denote (clauseValue (fun j:ℕ=>m j)) v=PermissionFixedPhaseBytes.number G)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (plan n z o p s).bits v m=PermissionIndexedFile.write G:=by
  let H:=((p.emit cost).text v).length;let u:=extend v H
  let R:=GlobalParityScopedBlocks.forward moveC s Fin.castSucc
  change (GlobalParityIndexedWrite.file (n.up.plus (idx k)) z.up o.up R).bits u m=_
  apply GlobalParityIndexedWrite.original _ _ _ R u m G
  · change n.up.eval u+(idx k).eval u=_;rw [Term.lifted,idx_val];exact (congrArg (n.eval v+·) (GlobalParityPhysicalJoin.length_ p v)).trans size
  · rw [Term.lifted];exact lo
  · rw [Term.lifted];exact hi
  · rw [GlobalParityScopedBlocks.exactMove (clauseValue (fun j:ℕ=>m j)) moveC (movedC _)]
    have drop_:u∘Fin.castSucc=v:=GlobalParityLocatedBlocks.drop_ id v _
    rw [drop_];exact same
#print axioms physical
end Paper7.GlobalParityCountedDeclarations

