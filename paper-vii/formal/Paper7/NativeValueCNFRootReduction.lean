import Paper7.NativeValueCNFRootVerify
import Paper7.NativeValueVerifierZero
import Paper7.GlobalParityNamedRequest

/-! The exact parsimonious reduction to the paper's fixed-density terminal
with its original single-namespace canonical CNF. Every verifier computation
actually prints the named Boolean circuit, its true gate clauses, the linear
padding, and the requested root precision. -/
noncomputable section
namespace Paper7.NativeValueOracle.CNFRoot
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation CountCompiler
  ReductionLanguages CircuitEncoding MainUniform Numbers
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1400000

abbrev Fixed:={p:CNFPad.Job//p.m≤2*p.n}
def fixedSource (p:Fixed):Files.Word:=source p.val
def fixedValue (p:Fixed):Files.Word:=output p.val
def padded (p:CNFPad.Job):Fixed:=
  ⟨⟨p.n+p.m,FixedDensity.added p.F,FixedDensity.wide _ p.three⟩,(FixedDensity.density p.F).2⟩

theorem padded_address {α:Type} (p:α→CNFPad.Job) (measured:∀x,(p x).n≤(CNFPad.raw (p x)).length):
    Prints (CNFPad.raw∘p) (fun x=>fixedSource (padded (p x))):=by
  let src:=CNFPad.raw∘p
  have vars:Prints src (fun x=>tally (p x).n):=by
    let f:=fun x=>CircuitEncoding.Code.field (p x).b (p x).n
    have number(x:α):BinaryIndex.value (f x)=(p x).n:=BinaryIndex.field_val _ _ (by have:=CNFPad.old_range (p x);omega)
    apply (CNFPad.bounded_number src f (fun x=>(src x).length) (CNFPad.variables_binary.reindex p) (copy src).length_ (fun x=>?_)).congr
    · intro x;rw [number]
    · rw [number];exact measured x
  have size:Prints src (fun x=>tally ((p x).n+(p x).m+1)):=
    (Capped.totalize (plus vars.computes (CNFPad.count_file.reindex p).computes)).successor
  exact size.both (CNFPad.original.reindex p)

variable (V:Verifier) (c d:ℕ) (positive:0<c)
private theorem pos (positive:0<c) (x:Input):0<(CountCompiler.circuit V c d x).inputs:=by
  rw [(CountCompiler.exact V c d x).1];exact Nat.mul_pos positive (pow_pos (Nat.succ_pos _) _)

def standard (x:Input):PermissionRightDeclaredFile.Instance:=GlobalParityNamedRequest.ready (FixedDensity.named V c d x) (pos V c d positive x)
def job (x:Input):CNFPad.Job:=let I:=standard V c d positive x;⟨I.vars,I.f,I.arity⟩

theorem formed:Prints Fields.bits (fun x=>CNFPad.raw (job V c d positive x)):=by
  let S:=fun x=>Code.write (FixedDensity.named V c d x)
  obtain ⟨M,o,f,A,e,clock,printed⟩:=PermissionFixedIndexedPrinter.original
  have go:Prints S (fun x=>CNFPad.raw (job V c d positive x)):=by
    unfold Prints
    refine ⟨M,o,f,A,e,clock,?_⟩;intro x
    let C:=FixedDensity.named V c d x
    have room:(CountCompiler.circuit V c d x).inputs≤(PermissionFixedRecordBytes.input C []).length:=by
      simpa only [PermissionFixedRecordBytes.input,List.append_nil] using FixedDensity.free_small (CountCompiler.circuit V c d x)
    have out:=printed _ C (pos V c d positive x) [] (by simp) room
    simpa only [PermissionFixedRecordBytes.input,List.append_nil] using out
  exact (FixedDensity.c1 V c d).then_ go

theorem reduced:Prints Fields.bits (fun x=>fixedSource (padded (job V c d positive x))):=by
  apply (formed V c d positive).then_ (padded_address (job V c d positive) (fun x=>?_))
  exact GlobalParityNamedRequest.bound (FixedDensity.named V c d x) (pos V c d positive x)

theorem value_eq (x:Input):fixedValue (padded (job V c d positive x))=Fields.natField (ReductionLanguages.paths V c d x):=by
  apply congrArg Fields.natField
  change FixedDensity.num (FixedDensity.added (job V c d positive x).F)=_
  rw [FixedDensity.count]
  apply (GlobalParityNamedRequest.counted (FixedDensity.named V c d x) (pos V c d positive x)).trans
  apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro y
  exact ExactWidth.truth V x (witnessCount c d x.1) y

theorem implies (solver:Prints fixedSource fixedValue):CountsInFP:=by
  rintro F ⟨V,c,d,same⟩
  by_cases positive:0<c
  · let formula:=fun x=>padded (job V c d positive x)
    apply ((reduced V c d positive).then_ (solver.reindex formula)).congr
    intro x;exact (value_eq V c d positive x).trans (congrArg Fields.natField (same x).symm)
  · have empty:c=0:=by omega
    subst c;apply (zero_fp V d).congr
    intro x;exact congrArg Fields.natField (same x).symm

theorem fixed_iff:Prints fixedSource fixedValue ↔ CountsInFP:=⟨implies,fun h=>(ordinary h).reindex Subtype.val⟩

end Paper7.NativeValueOracle.CNFRoot
#print axioms Paper7.NativeValueOracle.CNFRoot.formed
#print axioms Paper7.NativeValueOracle.CNFRoot.reduced
#print axioms Paper7.NativeValueOracle.CNFRoot.fixed_iff
