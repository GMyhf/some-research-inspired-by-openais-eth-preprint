import Paper7.NativeValueFixedDensity
import Paper7.NativeValueCountFP
import Paper7.CircuitLanguageExactWidthFinalFile
import Paper7.CircuitLanguageExactWidthCNFTransfer

/-! Real accepting-path hardness of the ordinary fixed-density root
address. Its input is the complete self-delimiting original width-three
CNF, with separate declared primary and definitional gate coordinates.
The fixed verifier, exact witness circuit, and full CNF are printed by
ordinary machines. Every witness has exactly one gate extension. -/
noncomputable section
namespace Paper7.NativeValueOracle.FixedDensity
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation CountCompiler
open NativeBoolean CircuitEncoding ReductionLanguages
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 800000

abbrev Ordinary:={q:IndexedCNF.Instance//GateCNF.fixedDensity q}
def source (q:Ordinary):Files.Word:=IndexedCNF.file.bits q.val
def report (q:Ordinary):Files.Word:=Fields.natField (GateCNF.paths q.val)
def named (V:Verifier) (c d:ℕ) (x:Input):=ExactWidth.Named.expanded (CountCompiler.circuit V c d x)
def formula (V:Verifier) (c d:ℕ) (x:Input):Ordinary:=
  ⟨GateCNF.original (named V c d x),(GateCNF.original_contract _).2.2.2.1⟩

theorem c1 (V:Verifier) (c d:ℕ):Prints Fields.bits (fun x=>Code.write (named V c d x)):=by
  let D:=CountCompiler.circuit V c d
  obtain ⟨Q,o,K,e,print_,_⟩:=CountCompiler.physical V c d
  have step:Prints Fields.bits (fun x=>Fields.bits (BinaryCode.query (D x))):=by
    apply Capped.at_file (D:=Q) (o:=o) (K:=K) (e:=e);intro x
    rw [Fields.word_bits,Fields.word_bits,show (Fields.bits x).length=x.1 from List.length_ofFn]
    exact print_ x
  obtain ⟨P,i,A,k,translate⟩:=ExactWidth.Named.translator
  have go:Prints (fun x=>Fields.bits (BinaryCode.query (D x))) (fun x=>Code.write (named V c d x)):=by
    apply Capped.at_file (D:=P) (o:=i) (K:=A) (e:=k);intro x
    have ok:Valid (ExactWidth.Named.base (D x).inputs) (D x).body:=(CountCompiler.exact V c d x).2.2.2.1
    rw [Fields.word_bits,show (Fields.bits (BinaryCode.query (D x))).length=(BinaryCode.query (D x)).1 from List.length_ofFn]
    exact translate (D x) ok
  exact step.then_ go

theorem free_small (D:Description):D.inputs≤(Code.write (ExactWidth.Named.expanded D)).length:=by
  rw [Code.size,ExactWidth.Named.expanded_gates];let g:=ExactWidth.Named.fileLength D+ExactWidth.Named.base D.inputs
  have free:D.inputs≤g:=by unfold g ExactWidth.Named.base;omega
  have h:g≤g*(6+2*Code.width D.inputs g):=Nat.le_mul_of_pos_right _ (by omega)
  change D.inputs≤g*(6+2*Code.width D.inputs g)+4*Code.width D.inputs g+1;omega

theorem created (V:Verifier) (c d:ℕ):Prints Fields.bits (fun x=>source (formula V c d x)):=by
  obtain ⟨P,i,K,e,ready⟩:=GateCNF.original_file
  let src:=fun x=>Code.write (named V c d x)
  have convert:Prints src (fun x=>source (formula V c d x)):=by
    apply Capped.at_file (D:=P) (o:=i) (K:=K*2^e) (e:=e);intro x
    let z:=named V c d x;let n:=(src x).length
    obtain ⟨t,bound,step⟩:=(ready z).1
    have small:(CountCompiler.circuit V c d x).inputs≤n:=free_small _
    have h:n+(CountCompiler.circuit V c d x).inputs+2≤2*(n+1):=by omega
    have lim:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left h e)
    rw [Nat.mul_pow,←Nat.mul_assoc] at lim
    exact ⟨t,bound.trans lim,step⟩
  exact (c1 V c d).then_ convert

theorem counts (V:Verifier) (c d:ℕ) (x:Input):GateCNF.paths (formula V c d x).val=ReductionLanguages.paths V c d x:=by
  let z:=named V c d x
  have h:= (GateCNF.original_contract z).2.2.2.2.1
  apply h.trans;apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro y
  exact ExactWidth.truth V x (witnessCount c d x.1) y

theorem root_implies (solver:Prints source report):CountsInFP:=by
  rintro F ⟨V,c,d,same⟩
  apply ((created V c d).then_ (solver.reindex (formula V c d))).congr;intro x
  exact congrArg Fields.natField ((counts V c d x).trans (same x).symm)

end Paper7.NativeValueOracle.FixedDensity
#print axioms Paper7.NativeValueOracle.FixedDensity.created
#print axioms Paper7.NativeValueOracle.FixedDensity.root_implies
