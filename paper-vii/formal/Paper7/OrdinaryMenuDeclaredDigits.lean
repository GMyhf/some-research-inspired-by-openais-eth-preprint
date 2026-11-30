import Paper7.AlgebraFrozenFrame

/-! The source's complete native read at a retained root uses the
physical working-ring index plus one. Its available width exceeds 8M. -/
namespace Paper7.NativeShadow.Frozen
open NativeNetwork NativePackets
variable {S A:Type} [CommRing S] {N:Net A} (G:Frozen S N)

theorem declared_width (p:ℕ) (t:G.Point):8*wires G.F.P<G.index p t+1:=by
  have room:8*wires G.F.P≤8*wires G.F.P*(G.a+1):=Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold index NativeBudget.extra
  omega
end Paper7.NativeShadow.Frozen
#print axioms Paper7.NativeShadow.Frozen.declared_width
