import Paper7.OrdinaryMenuDiagonalCNFLanguage

/-! The honest counting verifier can run directly on a physical
permission word which prints a chronological compact formula. Transport
uses the actual formula bytes, including its declared variable bound. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.CNFLanguage
open OrdinaryMenuPublic.LiteralFiles NativeDfsControl NativeDfsControl.Files
open NativeValueOracle NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation
open DefinitionalCNF OrdinaryPermissions ReductionLanguages
attribute [local irreducible] Prints Computes

theorem fromSource {X:Type} (raw:X→Files.Word) (form:X→CNFPad.Job)
    (print_:Prints raw (source∘form)):
    ∃F:Input→ℕ,SharpP F ∧ ∀x,F (Fields.word (raw x))=Nat.card (model (form x).F):=by
  let n:=fun x:X=>(form x).n
  let source_:=fun v:Padding.Var n=>pair (raw v.1) (List.ofFn v.2)
  let assign:=fun v:Padding.Var n=>(⟨form v.1,v.2⟩:CNFRoot.Assignment)
  let s:=copy source_
  have w:Prints raw (fun x=>tally (n x)):=print_.first
  have file:Prints source_ (verifySource∘assign):=(s.first.then_ (print_.reindex Sigma.fst)).both s.second
  have test:=file.then_ ((header.then_ CNFRoot.verifier).reindex assign)
  obtain ⟨F,member,result⟩:=Padding.ordinary raw n w (fun v=>CNFRoot.accepts (assign v)) test
  exact ⟨F,member,fun x=>(result x).trans
    (Nat.card_congr (Equiv.subtypeEquivRight (fun y=>CNFRoot.accepted ⟨form x,y⟩)))⟩
end Paper7.OrdinaryMenuDiagonal.CNFLanguage
#print axioms Paper7.OrdinaryMenuDiagonal.CNFLanguage.fromSource
