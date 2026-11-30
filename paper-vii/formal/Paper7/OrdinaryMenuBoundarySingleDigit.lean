import Paper7.OrdinaryMenuBoundaryPrepared
import Paper7.OrdinaryMenuOneCountFiles

/-! A bit of the full numerical probe on the positive-only ordinary
clause layout. The preprocessor writes the actual tensor rows from its
formula. The returned count is read at the specified index. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Bounded
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open OrdinaryMenuProbe NativeNetwork NativePackets CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes
variable {δ : ℕ}
abbrev domain := Target.domain (target (δ:=δ))
abbrev Cell := WeightedPaths.Cell (domain (δ:=δ))
structure Ask (δ : ℕ) where
  c : Cell (δ:=δ)
  digit : Fin c.a.physical.d.w
namespace Ask
abbrev n (a : Ask δ) := a.c.a.physical
def source (a : Ask δ) := pair a.n.raw (pair (pair (tally a.c.r.val) (tally a.c.i.val)) (tally a.digit.val))
def query (a : Ask δ) := WeightedPaths.Cell.source domain a.c
def value (a : Ask δ) := a.n.obj.π (deformation a.n.obj.F.P (leftValue a.n.obj.F) (rightValue a.n.obj.F)
  (weights a.n.obj.F.P a.n.obj.t a.n.obj.point))
def answer (a : Ask δ) := (WeightedPaths.coord domain a.c a.value).val.testBit a.digit.val
theorem written (three : 3≤δ) : Prints (source (δ:=δ)) query :=
  ((copy source).first.then_ ((prepared three).reindex (fun a:Ask δ=>a.c.a))).both (copy source).second.first
def returnFile (Z : Input→ℕ) (a : Ask δ) := pair a.source (Fields.natField (Z (Fields.word a.query)))
theorem one_count (three : 3≤δ) : ∃Z:Input→ℕ,SharpP Z ∧ Prints (source (δ:=δ)) query ∧
    Prints (returnFile Z (δ:=δ)) (fun a=>[a.answer]) ∧
    ∀a:Ask δ,(Z (Fields.word a.query)).testBit a.digit.val=a.answer := by
  obtain ⟨Z,member,one⟩:=Target.one (target (δ:=δ))
  have exact_ (a:Ask δ) : (Z (Fields.word a.query)).testBit a.digit.val=a.answer:=one a.c a.digit
  let s:=returnFile Z (δ:=δ)
  let out:=LiteralFiles.Layout.Native.Bounded.Ask.suffix s (fun a=>Z (Fields.word a.query))
    (fun a=>a.digit.val) (copy s).second (copy s).first.second.second
  exact ⟨Z,member,written three,out.congr (fun a=>congrArg (fun b:Bool=>[b]) (exact_ a)),exact_⟩
theorem single (three : 3≤δ) : ∃L:Files.Word→Bool,Nonempty (CountingLanguage.OneCount L) ∧
    ∀a:Ask δ,L a.source=a.answer := by
  obtain ⟨Z,mem,make,finish,_⟩:=one_count three
  exact CountingLanguage.from_exact _ _ _ Z mem make finish
end Ask
end Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Bounded
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Bounded.Ask.one_count
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Bounded.Ask.single
