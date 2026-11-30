import Paper7.RegionRamLift
/-! Original adaptive ground and signed D2 on the open bit-RAM frames.
Their finite programs and all seven numerical D1/D2 estimates are the
same constants and derivations used by the ordinary shared stack. -/
set_option maxHeartbeats 0 in
ram_frames Paper7.RegionHierarchy.Deployment.Demand.GroundFrames.GroundCode.site,
   Paper7.RegionHierarchy.Deployment.Demand.BatchFrames.Solver.signed

#print axioms Paper7.RegionHierarchy.Deployment.Demand.WithRam.GroundFrames.GroundCode.site
#print axioms Paper7.RegionHierarchy.Deployment.Demand.WithRam.BatchFrames.Solver.signed
