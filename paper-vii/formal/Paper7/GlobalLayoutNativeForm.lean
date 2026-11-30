import Paper7.GlobalLayoutCNFContraction
import Paper7.GlobalLayoutSignedSource
import Paper7.GlobalLayoutNativeDecode
import Paper7.NativeDfsRootDirectFile

/-! The canonical active root built on the actual signed chronological formula. -/
noncomputable section
namespace Paper7.GlobalLayout.SignedMedia
open SignedSource CNFPorts NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeValueOracle
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeBinary WordClass.Advice
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeNetwork NativeOrder
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

attribute [local irreducible] GlobalParitySignedModels.whole GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded GlobalParitySignedHost.raw PermissionDiagonalOrder.total PermissionExposedNamedFile.padded
set_option maxHeartbeats 130000
set_option maxRecDepth 6000
def rootFor (p:Form) (small:∀i,Fintype.card (CNFCloning.Fiber p.val.F i)≤3):FixedLegal.Original:=
  CNFActive.root (CNFActive.padded p) (CNFPadded.degree p CNFActive.k small) (CNFActive.enough p)
theorem padFile (k:ℕ):Prints CNFPorts.source (CNFPorts.source∘(fun p=>CNFPadded.form p k)):=
  CNFPadded.written k
theorem countPad (p:Form) (k:ℕ):Nat.card (OrdinaryPermissions.model (CNFPadded.form p k).val.F)=
    Nat.card (OrdinaryPermissions.model p.val.F):=Nat.card_congr (CNFPadded.models p.val.F k)
theorem strictCount (p:Form):Nat.card (OrdinaryPermissions.model p.val.F)<2^CNFLocal.precision p:=
  (FixedDensity.range_ p.val.F).trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (by unfold CNFLocal.precision;omega))
structure OriginalForm where
  input:Form
  small:∀i,Fintype.card (CNFCloning.Fiber input.val.F i)≤3
def given {n:ℕ} (F:DefinitionalCNF.CNF (Fin n)) (ok:GlobalParityHostBounds.Ready F):OriginalForm:=
  ⟨SignedSource.toForm F ok,ok.1⟩
def OriginalForm.pad (a:OriginalForm):=CNFActive.padded a.input
def OriginalForm.actual (a:OriginalForm):=rootFor a.input a.small
abbrev OriginalForm.r (a:OriginalForm):=FixedLegal.root a.actual
def OriginalForm.src (a:OriginalForm):=CNFPorts.source a.input
def OriginalForm.val (a:OriginalForm):=Nat.card (OrdinaryPermissions.model a.input.val.F)
def OriginalForm.answer (a:OriginalForm):=pair (FixedGeometry.geometry a.r) (FixedReply.data a.r)
theorem rootSource (p:Form) small cap:
    FixedLegal.source (CNFActive.root p small cap)=(CNFDirect.original p).source:=rfl
theorem paddedGraph (k:ℕ):Prints OriginalForm.src (fun a=>(CNFDirect.original (CNFPadded.form a.input k)).source):=
  ((padFile k).reindex OriginalForm.input).then_ (CNFDirect.ordinary.reindex (fun a:OriginalForm=>CNFPadded.form a.input k))
theorem prepareForm:Prints OriginalForm.src (FixedLegal.source∘OriginalForm.actual):=by
  apply (paddedGraph CNFActive.k).congr
  intro a
  exact (rootSource a.pad (CNFPadded.degree a.input CNFActive.k a.small) (CNFActive.enough a.input)).symm
theorem solveForm (hyp:CountsInFP):Prints OriginalForm.src OriginalForm.answer:=by
  have all_:=prepareForm.then_ ((FixedGeometry.original hyp).reindex OriginalForm.actual)
  exact all_.first.both all_.second.second
theorem preserveForm (a:OriginalForm):Nat.card (OrdinaryPermissions.model a.pad.val.F)=a.val:=
  countPad a.input CNFActive.k
theorem originalForm (a:OriginalForm):let b:=a.r.level
    contraction (Placed.net b.s b.L b.H)=(a.val:b.ring):=by
  rw [←preserveForm]
  exact CNFContraction.canonical a.pad (CNFPadded.degree a.input CNFActive.k a.small) (CNFActive.enough a.input)
end Paper7.GlobalLayout.SignedMedia
#print axioms Paper7.GlobalLayout.SignedMedia.solveForm
#print axioms Paper7.GlobalLayout.SignedMedia.originalForm
