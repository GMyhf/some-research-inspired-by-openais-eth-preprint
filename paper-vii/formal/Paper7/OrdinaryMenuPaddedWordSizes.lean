import Paper7.OrdinaryMenuPaddedMainSchedule
import Paper7.OrdinaryMenuPaddedDWordSize

/-! The two separate common-split restrictions have polynomially many
live pairs at the original root schedules on the same padded formula. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore
open PhysicalCells TwoPrinted OrdinaryPermissions DefinitionalCNF
open PermissionUniversalSchedule Filter
open scoped Classical Topology
attribute [local irreducible] HCPermissions.immutable
variable {N v k:ℕ} (root:Fin N) (seed:Pins N→Bool)


theorem main_word_power (fix:Fin k→Bool) (w:OrdinaryMenuPublic.Order (Variables root))
    (large:2≤N) (density:200000≤Nat.clog 2 N)
    (schedule:2*lengthSum (Padded.host (F root seed) fix)=mass (level_ root seed))
    (printed:(Padded.mainGroups ((Padded.vars (k:=k) w).n)*Padded.mainGroups ((Padded.vars (k:=k) w).n))^
      Padded.mainCoordinates ((Padded.vars (k:=k) w).n)≤2^(Padded.mainLog ((Padded.vars (k:=k) w).n)/128))
    (groups:0<Padded.mainGroups ((Padded.vars (k:=k) w).n)):
    (Padded.mainGroups ((Padded.vars (k:=k) w).n)^Padded.mainCoordinates ((Padded.vars (k:=k) w).n))^16
      ≤15360*N^4:=by
  let n:=(Padded.vars (k:=k) w).n
  let r:=Padded.mainGroups n
  let Q:=Padded.mainCoordinates n
  have names:n=Fintype.card (Variables root)+k:=by
    dsimp only [n]
    rw [(Padded.vars (k:=k) w).length_eq,Fintype.card_sum,Fintype.card_fin]
  have nbound:N≤n:=by
    rw [names]
    exact (Padded.core_names_large root large (PrintedWidths.positive_copies N)).trans (Nat.le_add_right ..)
  have nI:n≤lengthSum (Padded.host (F root seed) fix):=by
    rw [names,Padded.literal_count]
    exact Nat.add_le_add_right (Padded.core_names_le root seed) _
  have power:(r^Q)^256≤2*n:=printed_words r Q (Padded.mainLog n) n groups (by omega) printed rfl
  have small:(r^Q)^16≤(r^Q)^256:=Nat.pow_le_pow_right (Nat.pow_pos groups) (by decide)
  have total:=padded_population root seed large density
  have population:=PrintedWidths.population_upper large
  have nsize:2*n≤15360*N^4:=by nlinarith only [nI,schedule,total,population]
  exact small.trans (power.trans nsize)

end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.main_word_power
