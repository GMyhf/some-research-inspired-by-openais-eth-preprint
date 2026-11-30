import Paper7.OrdinaryMenuBareFixedQuery
import Paper7.OrdinaryMenuOriginalLinearBits
import Paper7.OrdinaryMenuPermissionCube

/-! All permission orders use the same total word-language and the same
counting oracle. Its preprocessing reads the original bare signs, including
on genuinely active small physical hosts. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns.Original
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open OrdinaryMenuDiagonal LiteralFiles LiteralFiles.Layout LiteralFiles.Layout.RootJob LiteralFiles.Explicit
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
private abbrev three : 3≤3:=by decide
structure Fields_ where
  j:PermissionRaw.Job
  node:Files.Word
  probe:Files.Word
  coeff:Files.Word
  digit:Files.Word
def raw (q:Fields_):=address (PermissionRaw.source q.j) q.node q.probe q.coeff q.digit
def expanded (q:Fields_):=address (CNFPad.raw (PermissionRaw.formula q.j)) q.node q.probe q.coeff q.digit
theorem prepared : Prints raw expanded:=
  address_map (PermissionRaw.written.reindex Fields_.j) Fields_.node Fields_.probe Fields_.coeff Fields_.digit
def before (j:PermissionRaw.Job) (z:Linear.Original.Small 3):Fields_:=
  ⟨j,tally z.2.val.1.val.val,tally z.2.val.2.1.val,tally z.2.val.2.2.1.val,tally z.2.val.2.2.2.val⟩
def after (q:Query):Fields_:=⟨q.1.val,Linear.node three (group_ q),Linear.probe three (group_ q),
  Linear.coord three (group_ q),Linear.digit three (group_ q)⟩
def SmallCorrect (T:Files.Word→Bool):Prop:=
  ∀(j:PermissionRaw.Job) (z:Linear.Original.Small 3),FiniteRoot.Linear.name z.1=PermissionRaw.formula j→
    T (raw (before j z))=FiniteRoot.Linear.value z

theorem one_all:∃T:Files.Word→Bool,Nonempty (CountingLanguage.OneCount T) ∧ SmallCorrect T ∧
    ∀q:Query,T (address_ q)=answer q:=by
  obtain ⟨K,⟨machine⟩,small,large⟩:=Linear.Original.one_all three 1 1
  obtain ⟨T,upper,valid⟩:=source_count raw expanded machine prepared
  refine ⟨T,upper,?_,?_⟩
  · intro j z same
    have parsed:PermissionIndexedFile.parse (CNFPad.raw (PermissionRaw.formula j))=
        some (⟨(FiniteRoot.Linear.name z.1).n,(FiniteRoot.Linear.name z.1).F⟩,[]):=by
      rw [same]
      simpa only [List.append_nil] using PermissionIndexedFile.read (PermissionRaw.formula j).F []
    exact (valid (before j z)).trans (small z _ [] parsed)
  · intro q
    let p:=PermissionRaw.formula q.1.val
    have cost:p.n≤(CNFPad.raw p).length:=(OrdinaryMenuDiagonal.PermissionRaw.ready q.1.val).2.2.2
    have cap:bounded 1 1 p:=covered (by decide) (by decide) p cost
    exact (valid (after q)).trans (Linear.Original.canonical three large (group_ q) cap)
#print axioms prepared
#print axioms one_all
end Paper7.OrdinaryMenuPublic.FixedSigns.Original
