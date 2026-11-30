import Paper7.DegreeThreePlaneTraceSteps
import Paper7.DegreeThreeCompilerInput

/-! The actual physical interpreter on the semantic instruction tape
writes the model's entire Boolean adjacency matrix. The code's size,
active flags and both endpoint banks match even on deleted slots. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
open PlaneCross PlaneCross.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle PermissionBridgeOrdinary
open scoped Classical
variable {L:Type} {W:Wired L}
theorem Stored.matrix {P:Presentation W} {G:PhysicalGraph} (S:Stored P.code G) (positive:0<P.code.n):
    G.allowed=(P.physical positive).allowed:=by
  rcases G with ⟨n,m,k,src,dst,flag,mark⟩
  obtain ⟨hn,hm,hs,hd,ha⟩:=S
  change P.code.n=n at hn;change P.code.m=m at hm
  subst n;subst m
  apply congrArg (GraphFile.mk P.code.n)
  funext u v
  apply Bool.decide_congr
  apply exists_congr;intro e
  change (flag e=true ∧ src e=u ∧ dst e=v) ↔ _
  have hsrc:(P.physical positive).src e=src e:=by
    apply Fin.ext;change P.code.src e.val%P.code.n=(src e).val
    have a:=hs e;change P.code.src e.val=(src e).val at a
    rw [a,Nat.mod_eq_of_lt (src e).isLt]
  have hdst:(P.physical positive).dst e=dst e:=by
    apply Fin.ext;change P.code.dst e.val%P.code.n=(dst e).val
    have a:=hd e;change P.code.dst e.val=(dst e).val at a
    rw [a,Nat.mod_eq_of_lt (dst e).isLt]
  change (flag e=true ∧ src e=u ∧ dst e=v) ↔ P.code.active e.val=true ∧ _ ∧ _
  rw [ha e,hsrc,hdst]

namespace Trace
variable {n m:ℕ}
def initialSource (T:ExactTable n m):Source:=⟨Initial.record n m,originalOps T,by
  obtain ⟨_,h,_⟩:=original_trace T;exact h.valid⟩
theorem matrix (T:ExactTable n m):(initialSource T).result.allowed=(Numeric.result T).allowed:=by
  obtain ⟨Z,exec,agree⟩:=original_trace T
  have h:(initialSource T).result=Z:=exec.result (initialSource T).valid
  rw [h];exact agree.matrix (positive T)

attribute [local irreducible] Computes Prints
theorem file:Computes (fun p:Compiler.Input=>(initialSource p.T).raw)
    (fun p=>(Numeric.result p.T).allowed.raw):=by
  have written:=Source.original.then_ (PhysicalGraph.allowed_file.reindex Source.result)
  exact (written.reindex (fun p:Compiler.Input=>initialSource p.T)).congr (fun p=>congrArg GraphFile.raw (matrix p.T))
end Trace
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.file
