import Paper7.OrdinaryMenuBoundedProbe
import Paper7.OrdinaryMenuProbeDigit

/-! Read one requested coordinate bit using a single ordinary counting
function. The preparation transducer constructs the full probe record
from the source CNF. The suffix transducer consumes the binary count
returned by that call and picks the original public digit. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Bounded
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original NativeDfsLeaf NativeDfsLeaf.RingFiles
open OrdinaryMenuProbe NativeNetwork NativePackets NativePublicNumbers CircuitEncoding.Code
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes
variable {δ:ℕ}
abbrev domain:=Target.domain (target (δ:=δ))
abbrev Cell:=WeightedPaths.Cell (domain (δ:=δ))
structure Ask(δ:ℕ) where
  c:Cell (δ:=δ)
  digit:Fin c.a.native.d.w
namespace Ask
abbrev n(a:Ask δ):=a.c.a.native
def address(a:Ask δ):=pair (tally a.c.r.val) (tally a.c.i.val)
def source(a:Ask δ):=pair a.n.src (pair a.address (tally a.digit.val))
def query(a:Ask δ):=WeightedPaths.Cell.source domain a.c
def value(a:Ask δ):=a.n.q.π (deformation a.n.q.F.P (leftValue a.n.q.F) (rightValue a.n.q.F)
   (weights a.n.q.F.P a.n.q.t a.n.q.point))
def answer(a:Ask δ):Bool:=(WeightedPaths.coord domain a.c a.value).val.testBit a.digit.val
theorem request(three:3≤δ):Prints (source (δ:=δ)) query:=
  ((copy source).first.then_ ((prepared three).reindex (fun a:Ask δ=>a.c.a))).both (copy source).second.first

def returnFile(Z:Input→ℕ)(a:Ask δ):=pair a.source (Fields.natField (Z (Fields.word a.query)))
theorem one_count (three:3≤δ):∃Z:Input→ℕ,SharpP Z ∧ Prints (source (δ:=δ)) query ∧
    Prints (returnFile Z (δ:=δ)) (fun a=>[a.answer]) ∧
    ∀a:Ask δ,(Z (Fields.word a.query)).testBit a.digit.val=a.answer:=by
  obtain ⟨Z,sharp,one⟩:=Target.one (target (δ:=δ))
  have law(a:Ask δ):(Z (Fields.word a.query)).testBit a.digit.val=a.answer:=one a.c a.digit
  let s:=returnFile Z (δ:=δ)
  let out:=suffix s (fun a=>Z (Fields.word a.query)) (fun a=>a.digit.val) (copy s).second (copy s).first.second.second
  exact ⟨Z,sharp,request three,out.congr (fun a=>congrArg (fun b:Bool=>[b]) (law a)),law⟩
end Ask
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Bounded
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Bounded.Ask.one_count
