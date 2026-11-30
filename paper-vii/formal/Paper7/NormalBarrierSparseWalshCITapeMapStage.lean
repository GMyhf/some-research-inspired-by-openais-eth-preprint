import Paper7.NormalBarrierSparseWalshCITapeMapRows
import Paper7.NormalBarrierSparseWalshCITapeLinearPipeline

/-! A long record-map stage with uniformly polynomial short rows can
be composed with an earlier ordinary execution on a compact source. -/
namespace Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform.Numbers

theorem mapStage {α R:Type} (src:α→Word) (f:MapRows.Spec R) (rs:α→List R) (M:α→ℕ)
    (head_:Computes f.row f.header) (emit:Computes f.row f.emit) (compact:N src M)
    (fit:∀p,∀r∈rs p,(f.row r).length≤M p):
    Stage src (fun p=>MapRows.file f (rs p)) (fun p=>MapRows.result f (rs p)) := by
  obtain ⟨D,o,A,a,run⟩:=MapRows.physical f head_ emit
  obtain ⟨J,j,width⟩:=shortNat compact
  have poly:PolyBound (fun n=>A*(J*(n+1)^j+1)^a):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,rate⟩:=poly
  refine ⟨D,o,K,k,?_⟩;intro p
  obtain ⟨u,cu,h⟩:=run (M p) (rs p) (fit p)
  have dims:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ (width p)) a)
  exact ⟨u,cu.trans (Nat.mul_le_mul_left _ (dims.trans (rate (src p).length))),h⟩

end Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
#print axioms Paper7.NormalBarrier.SparseWalshCI.LinearPipeline.mapStage

