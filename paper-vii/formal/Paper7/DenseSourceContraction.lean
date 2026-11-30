import Paper7.DenseMeshAlgebra

/-! Reindexing both kinds of physical ports by the actual packing
bijection recovers the unreordered original graph contraction. -/
noncomputable section
namespace Paper7.DenseCreation.Root
open NativeNetwork DenseMarginalFile ProductContraction FinitePrecision
open scoped BigOperators
attribute [local irreducible] PermissionModulusLift.lifted
set_option maxHeartbeats 700000

def rawTable (s : SideInput) (R : Type) [CommRing R] : Tables s.side.owner (Fin 2) R :=
  fun v t=>((s.side.tables v t : Word s.p).val : R)
def rawZ (x : Root) := partition x.L.side.owner x.R.side.owner (rawTable x.L x.integral) (rawTable x.R x.integral)

theorem literal {E : Type} (s : SideInput) (p : E ≃ Fin s.m) {R : Type} [CommRing R]
    (X : E→Bool) (v : Fin s.side.vertices) :
    (((s.tables p v (fun e=>X e.val)).val):R)=rawTable s R v (fun e=>SideInput.bit (X (p.symm e.val))) := by
  rfl

attribute [local irreducible] SideInput.tables SideInput.owner
theorem unplaced (x : Root) : contraction x.net=x.rawZ := by
  let e : (NativePackets.Row x.G→Bool)≃(Fin x.base.site.E→Fin 2):=x.ends.arrowCongr SideInput.bit
  let f:=fun y:Fin x.base.site.E→Fin 2=>sideValue x.L.side.owner (rawTable x.L x.integral) y*
    sideValue x.R.side.owner (rawTable x.R x.integral) y
  apply Eq.trans _ (e.sum_comp f)
  simp only [NativeNetwork.contraction,net,NativeNetwork.ofTables]
  apply Finset.sum_congr (by ext z;simp);intro X _
  apply congrArg₂ (·*·)
  · exact Finset.prod_congr (by ext z;simp) (fun v _=>literal x.L x.ends X v)
  · exact Finset.prod_congr (by ext z;simp) (fun v _=>literal x.R x.ends X v)

end Paper7.DenseCreation.Root
#print axioms Paper7.DenseCreation.Root.unplaced
