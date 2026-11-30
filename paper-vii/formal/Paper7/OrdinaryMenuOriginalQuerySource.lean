import Paper7.OrdinaryMenuCanonicalFile
import Paper7.OrdinaryMenuFiniteRootBank
import Paper7.OrdinaryMenuExplicitOneCount

/-! Move a one-count algorithm to the original compact input spelling
and retain all four original address fields. A single suffix table covers
the small, actually represented physical points. The declared-name cap
is charged to the supplied CNF bytes. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes

def Question.expanded (q:Question):=Explicit.address (LiteralFiles.source q.view.p)
  q.point q.probe q.coordinate q.digit
def Question.fits (q:Question) (C e:ℕ):Prop:=q.view.p.n≤C*((input q.view).length+1)^e

theorem input_view {w tail:Files.Word} (p:Formula)
    (ok:PermissionIndexedFile.parse w=some (⟨p.n,p.F⟩,tail)):
    ∃v:View,v.p=p ∧ v.tail=tail ∧ input v=w:=by
  obtain ⟨B,n,m,sep⟩:=accepted ok
  exact ⟨⟨p,B,tail,n,m⟩,rfl,rfl,sep.symm⟩

theorem all_headers {L:Files.Word→Bool} (o:CountingLanguage.OneCount L) (C e:ℕ):
    ∃T:Files.Word→Bool,Nonempty (CountingLanguage.OneCount T) ∧
      ∀q:Question,q.fits C e→T q.raw=L q.expanded:=by
  obtain ⟨g,pre,names⟩:=BoundedView.original C e
  let body:=fun q:Question=>input q.view
  let converted:=fun q:Question=>Explicit.address (g (body q)) q.point q.probe q.coordinate q.digit
  have prep:Prints Question.raw converted:=
    Explicit.address_map (pre.reindex body) Question.point Question.probe Question.coordinate Question.digit
  obtain ⟨T,one,valid⟩:=Explicit.source_count _ _ o prep
  refine ⟨T,one,?_⟩
  intro q fit
  have word:=names (input q.view) q.view.p q.view.tail (input_parsed q.view) fit
  exact (valid q).trans (congrArg (fun w=>L (Explicit.address w q.point q.probe q.coordinate q.digit)) word)

theorem all_sizes {A:Type} [Finite A] (name:A→Formula) (inj:Function.Injective name)
    (shape:A→FiniteRoot.Shape) (bit:FiniteRoot.Queries shape→Bool) (b:ℕ) (small:∀a,lam (name a)<b)
    {L:Files.Word→Bool} (o:CountingLanguage.OneCount L) (C e:ℕ):
    ∃T:Files.Word→Bool,Nonempty (CountingLanguage.OneCount T) ∧
      (∀(q:Question) (z:FiniteRoot.Queries shape),q.key=FiniteRoot.key name shape z→T q.raw=bit z) ∧
      ∀q:Question,b≤lam q.view.p→q.fits C e→T q.raw=L q.expanded:=by
  obtain ⟨K,⟨one⟩,known⟩:=all_headers o C e
  obtain ⟨T,machine,_,_,little,other⟩:=FiniteRoot.bank name inj shape bit one
  refine ⟨T,⟨machine⟩,little,?_⟩
  intro q large fits
  have diff (a:A):q.view.p≠name a:=by
    intro same
    have size:=small a
    rw [←same] at size
    omega
  exact (other q diff).trans (known q fits)

#print axioms input_view
#print axioms all_headers
#print axioms all_sizes
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
