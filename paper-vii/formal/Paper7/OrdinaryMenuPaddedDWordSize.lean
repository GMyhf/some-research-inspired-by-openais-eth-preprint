import Paper7.OrdinaryMenuPaddedPopulation
import Paper7.OrdinaryMenuSingleCuts

/-! The actual retained D source word at the original root schedule. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore
open PhysicalCells TwoPrinted OrdinaryPermissions DefinitionalCNF
open PermissionUniversalSchedule Filter
open scoped Classical Topology
attribute [local irreducible] HCPermissions.immutable
variable {N v:ℕ} (root:Fin N) (seed:Pins N→Bool)

theorem appendix_word_power (large:2≤N) (density:200000≤Nat.clog 2 N)
    (schedule:ar root seed=2*(v+1)):
    (64^(v+1))^16≤38912*N^4:=by
  let M:=wires root seed
  let L:=level_ root seed
  have pos:0<M:=genuine root seed large
  have records_:s₀ root seed≤M:=original_records root seed large
  have occurrences:M=2*lengthSum (F root seed):=by
    simp only [M,Fintype.card_prod,Fintype.card_bool,positions,Nat.mul_comm]
  have size:= (PermissionUniversalSchedule.sizes (s₀ root seed) (lengthSum (F root seed))).2.2
  change 2^L<128*(s₀ root seed+2*lengthSum (F root seed)+2) at size
  have upper:2^L≤512*M:=by omega
  have exponents:96*(v+1)≤L:=by
    change 2*(L/131072)=2*(v+1) at schedule
    omega
  have equal:(64^(v+1))^16=(2:ℕ)^(96*(v+1)):=by
    rw [show 64=(2:ℕ)^6 from rfl,←pow_mul,←pow_mul]
    congr 1;omega
  have core:M≤19*P (N:=N) (K:=printedK N):=by
    rw [occurrences]
    exact PhysicalCells.printed_density root seed density
  have population:=PrintedWidths.population_upper large
  rw [equal]
  exact (Nat.pow_le_pow_right (by decide) exponents).trans
    (upper.trans (by nlinarith only [core,population]))

end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.appendix_word_power
