import Paper7.GlobalParityMomentPrincipal
import Paper7.GlobalParityMomentBatch
import Paper7.NativeDfsFileArguments

/-! The ordinary matrix writer consumes only the received moment bits
and the three measured unary dimensions. It computes every row, column,
field product coefficient and signed entry word on its own tapes. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl NativeDfsControl.Files GlobalParityBinaryTower NativePublicNumbers NativeDfsBatch
open PermissionGaussianCapacity PermissionGaussianPhysicalCells CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
theorem product_from {α:Type} (src:α→Word) (a b:α→ℕ) (x:Prints src (fun z=>tally (a z))) (y:Prints src (fun z=>tally (b z))):
    Prints src (fun z=>tally (a z*b z)):=by
  apply (op2 src a b x y ((Term.var 0).times (.var 1))).congr;intro z;rw [Term.times_value];rfl
theorem quotient_remainder {α:Type} (src:α→Word) (a b:α→ℕ) (positive:∀z,0<b z)
    (x:Prints src (fun z=>tally (a z))) (y:Prints src (fun z=>tally (b z))):
    Prints src (fun z=>tally (a z/b z)) ∧ Prints src (fun z=>tally (a z%b z)):=by
  have q:=quotient_from src a b positive x y
  refine ⟨q,(op2 src a _ x (product_from src b _ y q) ((Term.var 0).minus (.var 1))).congr ?_⟩
  intro z;apply congrArg tally;change a z - b z * (a z / b z)=a z%b z
  have eq:=Nat.mod_add_div (a z) (b z);omega
theorem dimensions (j:Fin 3):Prints Principal.file (fun p=>tally (p.ns j)):=
  (copy Principal.file).first.then_ (tuple_field Principal.ns j)
theorem dimension_file:Prints Principal.file (fun p=>tally p.d):=product_from _ _ _ (dimensions 2) (dimensions 0)
theorem precision_file:Prints Principal.file (fun p=>tally p.prec):=by
  apply (op2 Principal.file _ _ dimension_file (constant Principal.file (tally 0))
    (PermissionGaussianMachine.precT (.var 0) (.var 1))).congr
  intro p;apply congrArg tally
  simp only [PermissionGaussianMachine.precT,Term.times_value,Term.plus,Term.eval,Bin.eval,Principal.prec,precision,work,bits]
  rfl
def entryFile (z:Entry):=Files.pair z.1.file (tally z.2.val)
theorem entry_file:Prints entryFile cellWord:=by
  have raw:=copy entryFile
  have parent:Prints entryFile (fun z=>z.1.file):=raw.first
  have idx:Prints entryFile (fun z=>tally z.2.val):=raw.second
  have d:=parent.then_ (dimension_file.reindex Sigma.fst)
  have m:=parent.then_ ((dimensions 0).reindex Sigma.fst)
  have t:=parent.then_ ((dimensions 1).reindex Sigma.fst)
  have rc:=quotient_remainder entryFile _ _ (fun z=>nonempty_dim z.1) idx d
  have pos (z:Entry):0<z.1.m:=by rw [Principal.m,dimension];exact Nat.two_pow_pos _
  have rows:=quotient_remainder entryFile _ _ pos rc.1 m
  have cols:=quotient_remainder entryFile _ _ pos rc.2 m
  have count:Prints entryFile (fun z=>tally (2*z.1.t-1)):=by
    apply (op2 entryFile _ _ t t (((Term.constant 2).times (.var 0)).minus (.constant 1))).congr
    intro z;rw [Term.minus,Term.eval,Bin.eval,Term.times_value];rfl
  have added:=op2 entryFile _ _ rows.1 cols.1 ((Term.var 0).plus (.var 1))
  have field:Prints entryFile (fun z=>Fields.bits (cellInput (location z))):=by
    apply Files.frame entryFile (by decide:5≤252) (fun z=>(location z).ns) (fun z=>(location z).bytes) _ parent.second
    intro j;fin_cases j
    · exact m
    · exact count
    · exact added
    · exact cols.2
    · exact rows.2
  have cell:=field.then_ (cell_file.reindex location)
  exact cell.append (blanks entryFile _ (parent.then_ (precision_file.reindex Sigma.fst)))
theorem written_matrix:Computes Principal.file (fun p=>p.job.bytes):=by
  have positions:=product_from Principal.file _ _ dimension_file dimension_file
  have each_:Computes entryFile (fun z=>piece z.1 z.2.val):=
    entry_file.computes.congr (fun z=>by rw [piece,dif_pos z.2.isLt])
  have matrix_:=Computes.batch Principal.file (fun p=>p.d*p.d) piece (fun p=>Nat.mul_pos (nonempty_dim p) (nonempty_dim p)) each_
  exact (((copy Principal.file).both positions).computes.then_ matrix_).congr matrix_file
#print axioms written_matrix
end Paper7.GlobalParityMoment
end
