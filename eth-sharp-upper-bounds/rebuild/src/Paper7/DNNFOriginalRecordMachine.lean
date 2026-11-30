import Paper7.DNNFOriginalMachineSchedule
import Paper7.WordMultiTapePhysicalRecords

/-! From the public row-access description and the actual instance file,
generate the instruction tape, physically rewind its head, and reuse
those bits to emit the certified projected DAG. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource OrdinaryFile OrdinaryFile.Writer OrdinaryScan BitRows BitStream WordSimulation DefinitionalCNF
open WordSimulation.MultiTape

def publicRecords (m n w : ℕ) (tree : Shape Unit) (sizes : List ℕ) (prune : Bool) :=
  let a:=addressWidth (m+n)
  let forms:=emptyRows sizes
  let S:=fixedShape a tree
  let P:=originalPlan S (rawSite w S (formulaPins a forms))
  let xs:=cells tree forms a
  let c:=withConstants (Block.seq P.compile (compiler m n P.layout.count w prune))
  Flat.jobs c (port xs) (xs.length+1) (descriptors (addressWidth m) (P.layout.count*2^w*5))

theorem records_correct (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool) :
    (publicRecords m n w (erased s) (F.map List.length) prune).flatMap RecordSource.instructions=code m n w s F prune := by
  exact (Flat.jobs_code ..).trans (schedule_exact ..)

theorem record_projection {V W : Type} [DecidableEq V] [DecidableEq W] {m n : ℕ} (e : V≃Fin m) (f : W≃Fin n)
    (w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool)
    (conn : s.asTree.connected) (cover : s.asTree.primal F) (hw : s.asTree.bounded w)
    (unique : prune=true→∀(x : V→Bool)(y z : W→Bool),Holds F (Sum.elim x y ∘ (joined e f).symm)→
      Holds F (Sum.elim x z ∘ (joined e f).symm)→y=z) :
    let src:=(sourceCodec (address (m+n))).bits (s,F)
    let jobs:=publicRecords m n w (erased s) (F.map List.length) prune
    let g:=(leaves s*(w+3)-1)*2^w*5
    let H:=bitsBound g (addressWidth m)
    let X:=growthArgument (addressWidth (m+n)) w (leaves s) (occurrences s).length (height s) F.length (literals F)
    let bound:=price src.length (2+growthPoly X) H
    ∃(out : Tape)(D : DAG V g),Flat.Output (Flat.compiledRun jobs (input src)) out ∧
      (file ((address m).via e)).parse out=some (⟨g,D⟩,[]) ∧ out.length≤H ∧
      (RecordSource.file jobs).length≤2*bound ∧ Flat.phases jobs≤6*bound ∧ D.Decomp ∧ (prune=true→D.Deterministic) ∧
      ∀x,D.sem x D.root ↔ ∃y : W→Bool,Holds F (Sum.elim x y ∘ (joined e f).symm) := by
  let jobs:=publicRecords m n w (erased s) (F.map List.length) prune
  obtain ⟨out,D,actual,fmt,sz,cost,dec,det,truth⟩:=source_machine e f w s F prune conn cover hw unique
  have eq : jobs.flatMap RecordSource.instructions=code m n w s F prune:=records_correct ..
  have printed:=Flat.from_physical jobs _ out (eq.symm ▸ actual)
  have small:=(RecordSource.Printer.relative_cost jobs).1
  have time:=Flat.phase_bound jobs
  rw [eq] at small time
  exact ⟨out,D,printed,fmt,sz,small.trans (Nat.mul_le_mul_left 2 cost),time.trans (Nat.mul_le_mul_left 6 cost),dec,det,truth⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.record_projection
