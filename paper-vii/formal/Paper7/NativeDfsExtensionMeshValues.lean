import Paper7.NativeDfsExtensionRows
import Paper7.NativeDfsProbeEvaluation
/-! The finite values are recoverable from exactly the mesh's ordered menu.
Their physical sample prefix consists of complete fixed-width coordinate
blocks, in consecutive ordinal order. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsActive NativeDfsActive.Control NativeDfsBudget NativeDfsBudget.Masked.Runtime
open NativePhysicalSlots NativePhysicalSlots.Packing NativeDfsLagrange.Original
open scoped BigOperators
abbrev Values (p : BinaryProfile) (q : Probes) := (j : Fin q.N)→Pick (q.visit j)→Fin 64→Element p.toProfile (q.node.sheet 7)
def probeValue (p : BinaryProfile) (v : Visit) (xs : Pick v→Fin 64→Element p.toProfile v.w) : Element p.toProfile v.w :=
  let f:=v.point.bank;let symb:=symbols (labels f.tag) f.d
  ∑a:NativeModeCount.PrintedMenu symb f.d.val f.n f.m,∏g,xs (Original.write symb a) g
def sample (p : BinaryProfile) (q : Probes) (vs : Values p q) (i : ℕ) : Element p.toProfile (q.node.sheet 7) :=
  if h:i<q.N then probeValue p (q.visit ⟨i,h⟩) (vs ⟨i,h⟩) else 0
def samples (p : BinaryProfile) (w i : ℕ) (xs : ℕ→Element p.toProfile w) :=
  (List.range i).flatMap (fun j=>data p.toProfile (xs j))
theorem partial_samples (p : BinaryProfile) (w i : ℕ) (xs : ℕ→Element p.toProfile w) :
    samples p w (i+1) xs=samples p w i xs++data p.toProfile (xs i) := by
  simp only [samples,List.range_succ,List.flatMap_append,List.flatMap_singleton]
theorem sample_table (m : MeshPoint) :
    samples m.profile (m.node.sheet 7) (m.node.sheet 8) m.y=m.chart.table := rfl
end Paper7.NativeDfsExtension
