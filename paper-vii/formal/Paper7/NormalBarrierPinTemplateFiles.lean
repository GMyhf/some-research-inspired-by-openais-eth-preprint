import Paper7.NormalBarrierOwnedTemplateFiles
import Paper7.NormalBarrierBucketFile

/-! Prepare a positive original-bit pin without changing a Boolean DAG.
At its unique owner the original test's false return is the complete
zero register. Every other atom is copied as before. -/
noncomputable section
namespace Paper7.NormalBarrier.PinTemplateFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open OwnedTemplateFiles QuotientRecovery CircuitLanguages CircuitLanguages.Preparation
attribute [local irreducible] Prints Computes

structure Input where
  layout : Layout
  pin : ℕ
def Input.source (a : Input):Word:=pair a.layout.source (tally a.pin)
def Input.marked (a : Input) (i : Fin a.layout.sites) (j : Fin a.layout.width):Word:=
  if (a.layout.marks j).owner=i.val then
    atom (a.layout.marks j).test (if j.val=a.pin then a.layout.zero else a.layout.one) (a.layout.weights j)
  else atom (a.layout.atSite i).accept a.layout.one a.layout.one
def Input.vertex (a : Input) (i : Fin a.layout.sites):Word:=
  let s:=a.layout.atSite i
  pair (tally s.ports) (pair (tally s.hidden) (pair (tally (a.layout.width+1))
    (pair (atom s.accept a.layout.zero a.layout.one) (table (a.marked i)))))
def Input.directory (a : Input):Word:=pair a.layout.context_ (table a.vertex)
abbrev AtSite:=At (fun a:Input=>a.layout.sites)
def AtSite.source:=indexed Input.source (fun a:Input=>a.layout.sites)
def AtSite.original (a : AtSite):OwnedTemplateFiles.AtSite:=⟨a.1.layout,a.2⟩
def AtSite.width (a : AtSite):=a.1.layout.width
abbrev AtMark:=At AtSite.width
def AtMark.source:=indexed AtSite.source AtSite.width
def AtMark.original (a : AtMark):OwnedTemplateFiles.AtMark:=⟨AtSite.original a.1,a.2⟩

theorem AtSite.prepared : Prints AtSite.source (OwnedTemplateFiles.AtSite.source ∘ AtSite.original):=
  (copy AtSite.source).first.first.both (copy AtSite.source).second

theorem AtMark.prepared : Prints AtMark.source (OwnedTemplateFiles.AtMark.source ∘ AtMark.original):=
  ((copy AtMark.source).first.then_ (AtSite.prepared.reindex Sigma.fst)).both (copy AtMark.source).second

theorem AtMark.written : Prints AtMark.source (fun a=>a.1.1.marked a.1.2 a.2) := by
  let src:=AtMark.source
  have old:=AtMark.prepared
  have test:=old.then_ (OwnedTemplateFiles.AtMark.actual.reindex AtMark.original)
  have weights:=old.then_ (OwnedTemplateFiles.AtMark.weight.reindex AtMark.original)
  have owner:=old.then_ (OwnedTemplateFiles.AtMark.own.reindex AtMark.original)
  have zero:Prints src (fun a=>a.1.1.layout.zero):=old.first.first.first.second.first
  have one:Prints src (fun a=>a.1.1.layout.one):=old.first.first.first.second.second
  have same:Flag src (fun a=>decide (a.2.val=a.1.1.pin)):=
    Isolation.BucketFile.equal_numbers (copy src).second (copy src).first.first.second
  have no:=NativeDfsLeaf.MaskFile.choose same zero one
  have accept:Prints src (fun a=>(a.1.1.layout.atSite a.1.2).accept):=
    (copy src).first.then_ ((AtSite.prepared.then_ (OwnedTemplateFiles.AtSite.actual.reindex AtSite.original)).second.second.reindex Sigma.fst)
  apply (NativeDfsLeaf.MaskFile.choose owner (test.second.both (no.both weights)) (accept.both (one.both one))).congr
  intro a
  by_cases own:(a.1.1.layout.marks a.2).owner=a.1.2.val <;>
    by_cases pin:a.2.val=a.1.1.pin <;>simp [Input.marked,atom,AtMark.original,AtSite.original,own,pin]

theorem AtSite.written : Prints AtSite.source (fun a=>a.1.vertex a.2) := by
  have old:=AtSite.prepared
  have site:=old.then_ (OwnedTemplateFiles.AtSite.actual.reindex AtSite.original)
  have count_:=old.then_ (OwnedTemplateFiles.AtSite.written_width.reindex AtSite.original)
  have body:=collect AtSite.source AtSite.width (fun a=>a.1.marked a.2) count_ AtMark.written
  have first:=site.second.second.both (old.first.first.second.first.both old.first.first.second.second)
  exact site.first.both (site.second.first.both (count_.successor.both (first.both body)))

theorem ordinary : Prints Input.source Input.directory := by
  have len:=count (fun a:Input=>OwnedTemplateFiles.Site.file ∘ a.layout.atSite) (copy Input.source).first.second.first.first
  exact (copy Input.source).first.first.first.both
    (collect Input.source (fun a=>a.layout.sites) Input.vertex len AtSite.written)

end Paper7.NormalBarrier.PinTemplateFiles
#print axioms Paper7.NormalBarrier.PinTemplateFiles.ordinary
