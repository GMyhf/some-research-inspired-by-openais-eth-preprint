import Paper7.NativeValueCNFRows
import Paper7.AlgebraPermissionExposedOrderedBytes
import Paper7.AlgebraPermissionExposedPositiveSerializer

/-! From every width-three CNF's single compact binary file the same ordinary
machine writes its canonical padded CNF. This covers arbitrarily many unused
variables, width zero, and every nullary clause. -/
noncomputable section
namespace Paper7.NativeValueOracle.CNFPad
open DefinitionalCNF NativeDfsControl NativeDfsControl.Files CircuitLanguages PermissionIndexedFile
  PermissionExposedInputFile PermissionExposedPositiveSerializer CircuitEncoding.Code MainUniform Numbers
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 900000

private theorem unit_file:Prints source (fun z=>block z.1.target (z.1.n+z.2.val)):=by
  exact (constant source [true,false,true]).append (named_variable source Sigma.fst
    (fun z:Row=>z.2.val) (fun z=>z.2.isLt.le) (copy source).first (copy source).computes.second)

theorem units_file:Prints raw (fun p=>clauses p.target (FixedDensity.units p.n p.m)):=by
  apply (ChoiceGrid.collect raw Job.m (fun p j=>block p.target (p.n+j.val)) count_file unit_file).congr
  intro p
  rw [show FixedDensity.units p.n p.m=PermissionExposedNamedFile.tail_ p.n p.m from rfl,bytes]
  change _=(List.range p.m).flatMap (fun j=>block p.target (p.n+j))
  rw [←List.map_coe_finRange,List.flatMap_map]

theorem padded_rows:Prints raw (fun p=>clauses p.target (FixedDensity.added p.F)):=by
  apply (old_clauses.append units_file).congr;intro p
  exact (PermissionExposedOrderedBytes.pad_bytes p.F p.m p.target).symm

theorem output_header:Prints raw (fun p=>header (p.n+p.m) (2*p.m) p.target):=by
  have lim(p:Job):2*p.m<2^p.target:=by have:=target_fit p;unfold Job.capacity at this;omega
  have rows_:Prints raw (fun p=>tally (2*p.m)):=Capped.totalize (mul (const raw 2) count_file.computes)
  have nword:=named_variable raw id Job.m (fun _=>le_rfl) (copy raw) count_file.computes
  have mword:=binaryId raw Job.target (fun p=>2*p.m) target_file rows_ lim
  exact (((target_file.append (constant raw [false])).append nword).append mword)

theorem original:Prints raw (fun p=>write (FixedDensity.added p.F)):=by
  apply (output_header.append padded_rows).congr
  intro p
  rw [PermissionIndexedFile.write,(FixedDensity.density p.F).1]
  rfl

theorem exact (p:Job):PermissionIndexedFile.parse (PermissionIndexedFile.write (FixedDensity.added p.F))=some (⟨p.n+p.m,FixedDensity.added p.F⟩,[]) ∧
    (FixedDensity.added p.F).length=2*p.m ∧ (FixedDensity.added p.F).length≤2*(p.n+p.m) ∧
    (∀c∈FixedDensity.added p.F,c.length≤3) ∧
    ((FixedDensity.num (FixedDensity.added p.F):FinitePrecision.Word (p.n+p.m+1))).val=FixedDensity.num p.F:=
  FixedDensity.original p.F p.three

end Paper7.NativeValueOracle.CNFPad
#print axioms Paper7.NativeValueOracle.CNFPad.original
#print axioms Paper7.NativeValueOracle.CNFPad.exact
