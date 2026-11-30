import Paper7.OrdinaryMenuLiteralNames
import Paper7.NativeValueCNFRootVerify

/-! Membership on the compact signed CNF itself. The input contains the
declared variable count followed by the chronological literal file. The
counting witness uses exactly one bit per declared variable. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.CNFLanguage
open OrdinaryMenuPublic.LiteralFiles NativeDfsControl NativeDfsControl.Files
open NativeValueOracle NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation
open DefinitionalCNF OrdinaryPermissions ReductionLanguages
attribute [local irreducible] Prints Computes
def verifySource (z:CNFRoot.Assignment):Files.Word:=pair (source z.1) (List.ofFn z.2)

theorem header:Prints verifySource CNFRoot.input:=by
  let file:=copy verifySource
  exact (file.first.first.successor.both file.first.second).both file.second

theorem count:∃F:Input→ℕ,SharpP F ∧ ∀j:CNFPad.Job,F (Fields.word (source j))=Nat.card (model j.F):=by
  obtain ⟨F,member,result⟩:=Padding.ordinary source CNFPad.Job.n (copy source).first CNFRoot.accepts
    (header.then_ CNFRoot.verifier)
  exact ⟨F,member,fun j=>(result j).trans
    (Nat.card_congr (Equiv.subtypeEquivRight (fun y=>CNFRoot.accepted ⟨j,y⟩)))⟩
end Paper7.OrdinaryMenuDiagonal.CNFLanguage
#print axioms Paper7.OrdinaryMenuDiagonal.CNFLanguage.header
#print axioms Paper7.OrdinaryMenuDiagonal.CNFLanguage.count
