import Paper7.DensePackedProbeJets
noncomputable section
namespace Paper7.DenseCreation.Packed
open DensePacketRing NativeDfsLagrange.Original NativeDfsLeaf.RingFiles PermissionModulusSchedule
open NativePackets RootProbes Polynomial TruncatedProbeMenu NativePhysicalSlots.File
attribute [local irreducible] RootProbes.localPolynomial SideInput.tables SideInput.owner

theorem polynomial_result (v : Packed) (ok : v.Original) (live : v.Live) : v.node.polynomial=v.sourcePoly := by
  let S:=v.node
  have value_ : S.value=fun j=>v.sourcePoly.eval (S.points j) := by
    funext j
    exact (value_eq v ok j).trans (getProbe_correct v.G (v.L.owner v.rows) (v.R.owner v.cols) (v.L.tables v.rows) (v.R.tables v.cols)
      (OriginalNode.base v.s v.w) v.t ok.1 ok.2 live.1 live.2 (S.points j))
  let f:=PermissionModulusLift.lifted v.s
  letI : Fact (Irreducible (f.map PermissionCoordinateUnramified.red)):=⟨PermissionModulusLift.irreducible v.s⟩
  have hs:=NativeDfsProbe.separated f (PermissionModulusLift.monic v.s) (real_degree v.s) v.w 1 (S.last+1) v.prec (by decide:0<1) ((dim v.s) ▸ v.room)
  have sep : NativeProbes.Separated S.points := by
    change NativeProbes.Separated (fun j : Fin (S.last+1)=>NativeDfsProbe.node f (degree v.s) v.w 1 j.val)
    rw [dim v.s];exact hs
  have deg : v.sourcePoly.natDegree<S.last+1 := by
    unfold sourcePoly
    rw [local_factor v.G (v.L.owner v.rows) (v.R.owner v.cols) (v.L.tables v.rows) (v.R.tables v.cols) (OriginalNode.base v.s v.w) v.t ok.1 ok.2 live.1 live.2]
    exact Nat.lt_succ_of_le ((natDegree_C_mul_le ..).trans (packet_degree v.G v.t _ _))
  change NativeProbes.interpolate S.points S.value=v.sourcePoly
  rw [value_];exact NativeProbes.interpolate_exact _ sep v.sourcePoly deg

end Paper7.DenseCreation.Packed
#print axioms Paper7.DenseCreation.Packed.polynomial_result
