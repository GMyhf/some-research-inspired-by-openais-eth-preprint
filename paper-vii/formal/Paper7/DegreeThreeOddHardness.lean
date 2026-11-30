import Paper7.DegreeThreeOriginalHardness
import Paper7.DegreeThreeOddMachine

/-! The same original degree-three core remains hard when every count
is odd. Both the two-branch verifier and graph printer are ordinary. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Hardness
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeValueOracle NativeDfsControl.Files
open PermissionBridgeOrdinary PermissionRepairVertices
open scoped Classical

theorem odd {f:Input→ℕ} (hf:SharpP f):
    ∃a:Input→ArcQuery,Prints Fields.bits (fun x=>(a x).raw) ∧
      ∀x,(a x).first≠(a x).second ∧
        (∀v,PermissionPureVertices.degree (MatrixArcs.arcs (a x).graph) v≤3) ∧
        let C:=PermissionCorePhysical.count (banned (MatrixArcs.arcs (a x).graph)) (a x).first (a x).second
        C=2*f x+1 ∧ Odd C ∧ 0<C ∧ (C-1)/2=f x:=by
  obtain ⟨a,file,sem⟩:=original (OddVerifier.closure hf)
  refine ⟨a,file,?_⟩
  intro x
  refine ⟨(sem x).1,(sem x).2.1,?_⟩
  dsimp only
  have count:=(sem x).2.2
  refine ⟨count,?_,?_,?_⟩
  · exact ⟨f x,by omega⟩
  · omega
  · omega

end Paper7.DegreeThreeHamiltonian.Hardness
#print axioms Paper7.DegreeThreeHamiltonian.Hardness.odd
