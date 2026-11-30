import Paper7.NativeDfsExtensionArithmetic
import Paper7.NativeDfsHermitePointRecords

/-! Actual ordinal samples are interpolated at their point-specific width.
The resulting e-coordinate coefficients are the consecutive Hermite rows
whose fields and order the physical parent requests. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLagrange NativeDfsSchedule
open NativeDfsOrigin.Table PermissionCoordinateInput PermissionJetRingRegisters PointRecords
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints

def meshElement (p : BinaryProfile) (z : NodePoint) : Type := Element p.toProfile (z.sheet 7)
section
attribute [local irreducible] meshElement NodePoint.sheet
structure MeshPoint where
  profile : BinaryProfile
  node : NodePoint
  positive : 0<node.parent.p
  fits : node.sheet 8≤2^profile.e
  y : ℕ→meshElement profile node
end

def MeshPoint.working (p : MeshPoint) : Use := ⟨p.profile,p.node.sheet 7,Nat.add_pos_left p.positive _⟩
def MeshPoint.chart (p : MeshPoint) : Chart :=
  ⟨p.working,p.node.sheet 8,p.node.sheet 6,p.y,Nat.add_pos_left (by decide:0<1) _,p.fits⟩
def MeshPoint.file (p : MeshPoint) := Files.pair p.profile.bytes (Files.pair p.node.file p.chart.table)
def MeshPoint.parent (p : MeshPoint) : NativeDfsOrigin.Table.Parent :=
  ⟨p.node.parent.site.E,p.node.parent.site.a,p.node.parent.u,p.node.parent.p,p.profile.e,p.positive⟩
def MeshPoint.cells (p : MeshPoint) (j k : ℕ) :=
  array p.profile.f p.profile.monic p.profile.deg (p.chart.polynomial.coeff j) (k/p.profile.e) (k%p.profile.e)
def MeshPoint.input (p : MeshPoint) : Input_ := ⟨p.parent,p.node.point,p.cells⟩

theorem MeshPoint.sheet_field (j : Fin 9) : Prints MeshPoint.file (fun p=>tally (p.node.sheet j)) :=
  (copy MeshPoint.file).second.first.then_ ((NodePoint.field j).reindex MeshPoint.node)

theorem MeshPoint.parent_field (j : Fin 9) : Prints MeshPoint.file (fun p=>tally (p.node.parent.fields j)) :=
  (copy MeshPoint.file).second.first.first.then_ ((NativeDfsActive.field j).reindex (fun p : MeshPoint=>p.node.parent))

theorem MeshPoint.coord_count : Prints MeshPoint.file (fun p=>tally p.profile.e) :=
  (copy MeshPoint.file).first.length_.congr (fun p=>by simp)

theorem MeshPoint.solved : Prints MeshPoint.file (Chart.result ∘ MeshPoint.chart) := by
  let src := MeshPoint.file
  have hdr := (MeshPoint.sheet_field 7).both (copy src).first
  have cfg := (MeshPoint.sheet_field 8).both (MeshPoint.sheet_field 6)
  have stack : Prints src (Chart.file ∘ MeshPoint.chart) := hdr.both (cfg.both (copy src).second.second)
  exact stack.then_ (NativeDfsExtension.chart.reindex MeshPoint.chart)

def MeshPoint.values (p : MeshPoint) : Fin 11→ℕ :=
  ![p.node.parent.site.E,2^p.node.parent.site.a,p.node.parent.site.a,p.node.parent.u,
    NativeMesh.height p.node.parent.site.E p.node.parent.u,p.node.parent.p,p.profile.e,p.node.point.val.val,0,
    p.node.sheet 6,p.node.sheet 7]

theorem MeshPoint.numbers (p : MeshPoint) : p.input.v=p.values := rfl

theorem MeshPoint.parameters (j : Fin 11) : Prints MeshPoint.file (fun p=>tally (p.values j)) := by
  fin_cases j
  · exact MeshPoint.parent_field 0
  · exact MeshPoint.sheet_field 2
  · exact MeshPoint.sheet_field 1
  · exact MeshPoint.sheet_field 0
  · exact MeshPoint.sheet_field 5
  · exact MeshPoint.parent_field 6
  · exact MeshPoint.coord_count
  · exact (copy MeshPoint.file).second.first.second
  · exact constant _ []
  · exact MeshPoint.sheet_field 6
  · exact MeshPoint.sheet_field 7

theorem MeshPoint.word_array (p : MeshPoint) :
    p.chart.result=Rows.contents p.input.v p.input.xs := by
  change vectors _ 1 p.profile.e _ _=Rows.contents p.input.v p.input.xs
  unfold vectors Rows.contents xBlock
  simp only [Nat.one_mul]
  rfl

attribute [local irreducible] MeshPoint.chart MeshPoint.values MeshPoint.cells

theorem MeshPoint.physical_parameters (j : Fin 11) : Prints MeshPoint.file (fun p=>tally (p.input.v j)) :=
  (MeshPoint.parameters j).congr (fun p=>congrArg tally (congrFun p.numbers.symm j))

theorem MeshPoint.physical_words : Prints MeshPoint.file (fun p=>Rows.contents p.input.v p.input.xs) :=
  MeshPoint.solved.congr MeshPoint.word_array

private theorem prepared_input {α : Type} (src : α→Files.Word) (i : α→Input_)
    (fields : ∀j,Prints src (fun p=>tally ((i p).v j)))
    (body : Prints src (fun p=>Rows.contents (i p).v (i p).xs)) :
    Prints src (Input_.source ∘ i) := by
  unfold Function.comp Input_.source
  exact frame src (by decide:11≤252) (fun p=>(i p).v) (fun p=>Rows.contents (i p).v (i p).xs) fields body

attribute [local irreducible] Input_.source Rows.contents Input_.v MeshPoint.input

theorem MeshPoint.prepared : Prints MeshPoint.file (Input_.source ∘ MeshPoint.input) :=
  prepared_input MeshPoint.file MeshPoint.input MeshPoint.physical_parameters MeshPoint.physical_words

attribute [local irreducible] Input_.records

theorem MeshPoint.collected : Prints MeshPoint.file (fun p=>recordFile p.input.records) :=
  MeshPoint.prepared.then_ (point_records.reindex MeshPoint.input)

end Paper7.NativeDfsExtension
