import Paper7.DenseMarginalLocalFile
import Paper7.DenseMarginalGraphData
import Paper7.MainUniformClauseRawFile

/-! A port-labelled side of a bipartite graph is described by edge
endpoint/port records and one dense table per vertex. The graph
incidence invariant identifies exactly the original incident edges. -/
noncomputable section
namespace Paper7.DenseMarginalFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers ProductContraction
open scoped BigOperators
attribute [local irreducible] Computes Prints

namespace Side
variable {e q w : ℕ} (S : Side e q w)
def table (colors : 0 < q) (bits : 0 < w) (v : Fin S.vertices) : Source :=
  ⟨q, S.arity v, w, colors, bits, S.value v⟩

def incidence (j : Fin e) : Files.Word := pair (tally (S.owner j).val) (tally (S.port j).2.val)
def file (colors : 0 < q) (bits : 0 < w) : Files.Word :=
  pair (tally S.vertices) (pair (Records.serial (List.ofFn S.incidence))
    (Records.serial (List.ofFn (fun v => (S.table colors bits v).file))))

end Side

structure Bank where
  edges : ℕ
  colors : ℕ
  width : ℕ
  positive : 0 < colors
  bits : 0 < width
  side : Side edges colors width

namespace Bank
def file (p : Bank) := p.side.file p.positive p.bits
abbrev V (p : Bank) := Fin p.side.vertices
abbrev E (p : Bank) := Fin p.edges
def table (p : Bank) (v : p.V) := p.side.table p.positive p.bits v

theorem table_file {α : Type} {src : α → Files.Word} (p : α → Bank) (v : (x : α) → (p x).V)
    (old : Computes src (file ∘ p)) (index : N src (fun x => (v x).val)) :
    Computes src (fun x => ((p x).table (v x)).file) :=
  ClausePrefix.Raw.getFin (fun x z => ((p x).table z).file) v old.second.second index

theorem incidence_file {α : Type} {src : α → Files.Word} (p : α → Bank) (j : (x : α) → (p x).E)
    (old : Computes src (file ∘ p)) (index : N src (fun x => (j x).val)) :
    Computes src (fun x => (p x).side.incidence (j x)) :=
  ClausePrefix.Raw.getFin (fun x => (p x).side.incidence) j old.second.first index

theorem total_file {α : Type} {src : α → Files.Word} (p : α → Bank) (v : (x : α) → (p x).V)
    (old : Computes src (file ∘ p)) (index : N src (fun x => (v x).val)) :
    Words.Out src (width ∘ p) (fun x => total ((p x).side.tables (v x))) := by
  apply ((table_file p v old index).then_ (Source.total_file.reindex (fun x => (p x).table (v x)))).congr
  intro x
  exact congrArg (fun z : ℤ => NativeBinary.encode (p x).width (z : FinitePrecision.Word (p x).width))
    ((p x).side.total_eq (v x)).symm

theorem marginal_file {α : Type} {src : α → Files.Word} (p : α → Bank) (j : (x : α) → (p x).E)
    (a : (x : α) → Fin (p x).colors) (old : Computes src (file ∘ p))
    (index : N src (fun x => (j x).val)) (label : N src (fun x => (a x).val)) :
    Words.Out src (width ∘ p) (fun x => portMarginal (p x).side.owner (p x).side.tables (j x) (a x)) := by
  let v := fun x => (p x).side.owner (j x)
  let pin := fun x => (⟨(p x).table (v x), ((p x).side.port (j x)).2, a x⟩ : Pin)
  have ends := incidence_file p j old index
  have source := table_file p v old ends.first
  have ask : Computes src (Pin.file ∘ pin) := source.both (ends.second.both label)
  apply (ask.then_ (Pin.marginal_file.reindex pin)).congr
  intro x
  exact congrArg (fun z : ℤ => NativeBinary.encode (p x).width (z : FinitePrecision.Word (p x).width))
    ((p x).side.marginal_eq (j x) (a x)).symm

end Bank
end Paper7.DenseMarginalFile
#print axioms Paper7.DenseMarginalFile.Bank.marginal_file
#print axioms Paper7.DenseMarginalFile.Bank.total_file
