import Paper7.OrdinaryMenuProbeValue

/-! The reduced ordinate of a generic physical signed or positive
source is its complete tensor contraction in the very same packing. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload
open OrdinaryMenuProbe NativeNetwork NativePackets NativeDfsActive
open Boundary.Literal
attribute [local irreducible] PermissionModulusLift.lifted NativePackets.deformation NativeNetwork.leftValue NativeNetwork.rightValue
  NativePackets.weights Placed.reduceAt NativeDfsProbe.Integral.liftPoint SourceSeats.pack Boundary.placement

theorem signed_target (n:Layout.Native):
    reduced (signed n.l n.t) n.d=n.q.π (deformation n.q.F.P (leftValue n.q.F) (rightValue n.q.F)
      (weights n.q.F.P n.q.t n.q.point)) := rfl

theorem positive_target (n:Physical):
    reduced (positive n) n.d=n.obj.π (deformation n.obj.F.P (leftValue n.obj.F) (rightValue n.obj.F)
      (weights n.obj.F.P n.obj.t n.obj.point)) := rfl

#print axioms signed_target
#print axioms positive_target
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload
