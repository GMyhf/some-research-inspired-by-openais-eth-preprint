import Paper7.OrdinaryMenuLargeHamiltonian
import Paper7.OrdinaryMenuRegularCountGeometry
import Paper7.OrdinaryMenuRegularOrderFiles
import Paper7.OrdinaryMenuRegularRowFiles

/-! Every binary verifier input yields an actual original planar cubic matrix with the exact multiplicity of its own order computable by the issued ordinary machine. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.RegularRows
open DegreeThreeHamiltonian NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionBridgeOrdinary
open scoped Classical

attribute [local irreducible] Prints Computes

theorem hard_graphs (extra:ℕ) {f:Input→ℕ} (hf:SharpP f):
    ∃p:Input→Compiler.Input,Prints Fields.bits (fun x=>(Regular.Matrix.host (p x)).raw) ∧
      Prints Fields.bits (fun x=>tally (PhysicalCells.printedK (Regular.Matrix.host (p x)).graph.n)) ∧
      ∀x,extra≤(Regular.Matrix.host (p x)).graph.n ∧ Regular.Matrix.admissible (Regular.Matrix.host (p x)) ∧
        Nat.card (Regular.Matrix.host (p x)).Cycles=f x:=by
  obtain ⟨V,b,d,compute⟩:=hf
  let src:=ExactVerifier.target V b d
  let pos₀:=Regular.Matrix.rows V b d
  let large:=max (2^16) extra
  let core:=fun x:Input=>LargeHamiltonian.expanded large (src x) (pos₀ x)
  let N:=fun x:Input=>(Regular.Matrix.host (core x)).graph.n
  let q:=fun x:Input=>RegularOrder.blocks (N x)
  let p:=fun x:Input=>augmented (core x) (q x)
  have coreFile:Prints Fields.bits (fun x=>(core x).raw):=
    Capped.totalize (RepeatedRows.written (fun x=>(src x).T) large pos₀ (ExactVerifier.original V b d).computes)
  have G:Prints Fields.bits (fun x=>(Regular.Matrix.host (core x)).raw):=
    coreFile.then_ ((Capped.totalize Regular.Matrix.physical).reindex core)
  obtain ⟨log_,blocks_⟩:=RegularOrder.public_numbers Fields.bits N G.first
  have pos (x:Input):0<(core x).m:=Nat.add_pos_left (pos₀ x) large
  have sized (x:Input):large≤N x:=LargeHamiltonian.size large (src x) (pos₀ x)
  have tall (x:Input):16≤GlobalParityPrintedPadding.q (N x):=by
    change 15<Nat.clog 2 (N x+2)
    apply (Nat.lt_clog_iff_pow_lt (by decide:1<2)).mpr
    have lo:2^16≤N x:=(Nat.le_max_left _ _).trans (sized x)
    omega
  have growth (x:Input):(Regular.Matrix.host (p x)).graph.n=N x+80*q x:=increased (core x) (q x)
  have clock (x:Input):PhysicalCells.printedK (Regular.Matrix.host (p x)).graph.n=(GlobalParityPrintedPadding.q (N x))^2:=
    (congrArg PhysicalCells.printedK (growth x)).trans (RegularOrder.tuned (N x) (tall x))
  have paddedFile:Prints Fields.bits (fun x=>(p x).raw):=Capped.totalize (print_table (fun x=>(core x).T) q blocks_.computes pos coreFile.computes)
  have copies:=Capped.totalize (MainUniform.Numbers.timesPower 2 log_.computes)
  refine ⟨p,paddedFile.then_ ((Capped.totalize Regular.Matrix.physical).reindex p),copies.congr (fun x=>congrArg tally (clock x).symm),?_⟩
  intro x
  have used:(core x).T.Live:=RepeatedRows.live (src x).T large (pos₀ x) (ExactVerifier.live V b d x)
  have both:=Regular.Matrix.original_table (p x) (live (core x).T (q x) used) (Nat.add_pos_left (pos x) (q x))
  obtain ⟨admissible,⟨bij⟩⟩:=both
  have oldModels:Nat.card (core x).T.Models=f x:=(Nat.card_congr (RepeatedRows.sameModels (src x).T large (pos₀ x))).trans
    ((ExactVerifier.counted V b d x).trans (compute x).symm)
  have minimum:extra≤N x:=(Nat.le_max_right _ _).trans (sized x)
  refine ⟨?_,admissible,(Nat.card_congr bij).symm.trans ((Nat.card_congr (models (core x).T (q x))).trans oldModels)⟩
  rw [growth];exact minimum.trans (Nat.le_add_right _ _)
#print axioms hard_graphs
end Paper7.OrdinaryMenuDiagonal.RegularRows
