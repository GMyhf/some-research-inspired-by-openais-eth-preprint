import Paper7.FourCloneMomentCompletedOriginal
import Paper7.FourCloneMomentCompletedBitPrice

/-! The polynomial postprocessor and the joint first-coefficient
evaluator use the same displayed root source. A single ordinary
interpolator works at the actual declared width for every pin order. -/
noncomputable section
namespace Paper7.FourCloneMoment.Triangles
open CNF Label OriginalFile PaperRing NativeNetwork Locations PermissionSchedule NativeDfsLagrange NativeDfsLagrange.Original NativeGraphQuery
  PermissionJetRingRegisters PermissionModulusSchedule CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial BigOperators Classical
theorem completed_price {W:Type} [Fintype W] [DecidableEq W] (H:Finset (W×W)) (reg:∀w,GraphCutMoments.degree H w=3)
    (simple:∀e:H,e.val.1≠e.val.2) {nw ne:ℕ} (vi:W≃Fin nw) (ei:H≃Fin ne)
    (large:4≤appendixDepth (inputSize (graph H reg))):
    let gr:=G H reg;let key:=key_ H reg;let deg:=cubic_ H reg simple;let v:=vertexIds vi;let e:=edgeIds H reg simple vi ei
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C d:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^d) ∧ ∀σ:Vertex W→Bool,
      restored10 gr key deg v e ei large (payload gr key deg v e ei σ large)=σ ∧
      Fintype.card (Request gr key deg v e ei σ)=Fintype.card (Vertex W)*(10*M gr+1) ∧
      entireWork gr key deg v e ei σ large C d≤wholeCap (Fintype.card (Vertex W)) (M gr) C d ∧
      ∀t:Us_ gr key deg v e ei,∀b:Seats_ gr key deg v e ei σ t,
        let values:=payload gr key deg v e ei σ large t b;let s:=inputSize gr;let q:=TenMenu.budget gr
        let poly:=NativeProbes.interpolate (fun j:Fin (TenMenu.points gr)=>TenMenu.bins s q j.val) values
        Fields.bits (f (TenMenu.sampleFile gr values))=vectors q 1 (PermissionModulusSchedule.degree s) 2
          (fun j=>array _ (PermissionModulusLift.monic s) (NativeDfsLagrange.Original.real_degree s) (poly.coeff j)):=by
  intro gr key deg v e
  obtain ⟨D,o,f,C,d,clk,read_⟩:=TenMenu.written gr deg
  refine ⟨D,o,f,C,d,clk,?_⟩;intro σ
  exact ⟨completedSigns gr key deg v e ei σ large (perfect H reg),register_count gr key deg v e ei σ,
    all_bits gr key deg v e ei σ large (perfect H reg) C d,fun t b=>read_ large (payload gr key deg v e ei σ large t b)⟩
end Paper7.FourCloneMoment.Triangles
#print axioms Paper7.FourCloneMoment.Triangles.completed_price
