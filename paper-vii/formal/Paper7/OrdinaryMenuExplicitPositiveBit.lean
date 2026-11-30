import Paper7.OrdinaryMenuExplicitBounds
import Paper7.OrdinaryMenuBoundaryCompact

/-! The positive-only packing's single numerical question uses its actual CNF, node, probe, basis position and bit. Its one-query verifier can be checked independently of the list recovery. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive
open NormalBarrier.QuotientRecovery
open Layout NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Boundary.Literal.Original
attribute [local irreducible] Prints Computes
variable {δ:ℕ} (three:3≤δ)
def body (q:Address δ three):Formula:=q.job.l.p
def node_ (q:Address δ three):=tally q.point.val.val
def probe_ (q:Address δ three):=tally q.probe.val
def coord_ (q:Address δ three):=tally q.coordinate.val
def digit_ (q:Address δ three):=tally q.digit.val
def query (q:Address δ three):=address (CNFPad.raw (body three q)) (node_ three q) (probe_ three q) (coord_ three q) (digit_ three q)

theorem one (C e:ℕ):∃K:Files.Word→Bool,Nonempty (CountingLanguage.OneCount K) ∧
    ∀q:Address δ three,bounded C e (body three q)→K (query three q)=q.ask.answer:=by
  obtain ⟨L,⟨machine⟩,under⟩:=Address.one_count (δ:=δ) (three:=three)
  let V:Type:={q:Address δ three//bounded C e (body three q)}
  let item:V→Address δ three:=Subtype.val
  obtain ⟨K,k,yes⟩:=binary_addresses (body three∘item) C e (fun p:V=>p.property)
    (node_ three∘item) (probe_ three∘item) (coord_ three∘item) (digit_ three∘item) machine
  exact ⟨K,k,fun q fit=>(yes (⟨q,fit⟩:V)).trans (under q)⟩

#print axioms one
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive
