import Paper7.OrdinaryMenuExplicitCNFCap
import Paper7.OrdinaryMenuOneCountFiles

/-! Carry the single counting call across the original bounded compact
CNF encoding while keeping the node, probe, basis and digit addresses.
The polynomial bound is on the signed formula's own byte length. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

theorem source_count {X:Type} (raw old:X→Files.Word) {L:Files.Word→Bool}
    (one:CountingLanguage.OneCount L) (convert:Prints raw old):
    ∃K:Files.Word→Bool,Nonempty (CountingLanguage.OneCount K) ∧ ∀x,K (raw x)=L (old x):=by
  obtain ⟨g,machine,h⟩:=CountingLanguage.extend convert
  let q:=one.q∘g
  let s:=fun w:Files.Word=>pair w (Fields.natField (one.Z (Fields.word (q w))))
  have front:Prints s (fun w=>pair (g w) (Fields.natField (one.Z (Fields.word (q w))))) :=
    ((copy s).first.then_ machine).both (copy s).second
  have k:CountingLanguage.OneCount (L∘g):=
    ⟨one.Z,one.member,q,machine.then_ (one.prepare.reindex g),front.then_ (one.after_.reindex g)⟩
  exact ⟨L∘g,⟨k⟩,fun x=>congrArg L (h x)⟩

theorem binary_addresses {X:Type} (F:X→Formula) (C d:ℕ)
    (cap:∀x,(F x).n≤C*((CNFPad.raw (F x)).length+1)^d)
    (pt probe coord digit:X→Files.Word) {L:Files.Word→Bool} (one:CountingLanguage.OneCount L):
    ∃K:Files.Word→Bool,Nonempty (CountingLanguage.OneCount K) ∧
      ∀x,K (address (CNFPad.raw (F x)) (pt x) (probe x) (coord x) (digit x)) =
        L (address (LiteralFiles.source (F x)) (pt x) (probe x) (coord x) (digit x)):=
  source_count _ _ one (original_addresses F C d cap pt probe coord digit).1

#print axioms source_count
#print axioms binary_addresses
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit
