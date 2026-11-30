import Paper7.QuadraticVerifierPhysicalOutputCount
import Paper7.QuadraticVerifierPhysicalRelayExact

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay

/-- The output has a fixed public start on the actual final RAM tape. Its
unary bit length followed by that many binary digits is self-delimiting. -/
theorem original_file:Counted sourceMachine Walsh.Exported.routine Walsh.Exported.spec:=
  compute sourceMachine Walsh.Exported.routine Walsh.Exported.spec Walsh.Exported.solves

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.original_file

