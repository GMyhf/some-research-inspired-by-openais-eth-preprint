import Paper7.OrdinaryMenuOrderedPopulation
import Paper7.OrdinaryMenuOrderedSourcePins
import Paper7.OrdinaryMenuPaddedArity
import Paper7.OrdinaryMenuPaddedPopulation

/-! Numerical growth and collision room of the chronological permission
core. The input variable declarations, literal incidence count and original
schedule are taken from its numerical CNF. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedExtents
open DefinitionalCNF CNFCloning HCSwitch HCPermissions CopyCuts OrdinaryPermissions PhysicalCells
open PermissionDiagonalOrder GlobalParitySignedModels GlobalParityCompleteHost PermissionUniversalSchedule
open OrdinaryMenuCore
open scoped Classical

structure Input where
  d : ℕ
  spin : Pin (PermanentEncoding.Edge (loopless (d+1))) (printedK (d+1))→Bool

namespace Input
abbrev N (p : Input) := p.d+1
abbrev k (p : Input) := printedK p.N
abbrev n (p : Input) := total (base p.d (w p.d) p.k p.spin)
def F (p : Input) : CNF (Fin p.n) := form p.d (w p.d) p.k p.spin
def sites (p : Input) := lengthSum p.F
def records (p : Input) := p.n+p.F.length
def level (p : Input) := depth p.records p.sites
def ar (p : Input) := 2*(p.level/131072)
def pins (p : Input) : CopyCuts.Port p.N p.k ↪ Position p.F := OrderedSourcePins.positive p.d (w p.d) p.k p.spin

attribute [local irreducible] HCPermissions.immutable form

theorem ready (p : Input) : GlobalParityHostBounds.Ready p.F:= GlobalParityHostBounds.formed p.d p.k p.spin

theorem used (p : Input) : p.n≤p.sites := OrderedPopulation.declarations p.F p.ready.2.2.1

theorem large_names (p : Input) (large : 2≤p.N) : p.N≤p.n :=
  (Padded.core_names_large (K:=p.k) (0:Fin p.N) large (PrintedWidths.positive_copies p.N)).trans_eq
    ((OccurrenceCycle.copy_count (template (K:=p.k) (loopless p.N) 0)).trans (OrderedMass.input_size p.d p.k p.spin).symm)

theorem record_bound (p : Input) (large : 2≤p.N) : p.records≤2*p.sites :=
  OrderedPopulation.vertices p.d p.k p.spin large (PrintedWidths.positive_copies p.N)

theorem count_pins (p : Input) : PhysicalCells.P (N:=p.N) (K:=p.k)≤p.sites :=
  (Fintype.card_le_of_embedding p.pins).trans_eq (PhysicalCells.positions p.F)

theorem wires (p : Input) : Fintype.card (Position p.F×Bool)=2*p.sites := by
  rw [Fintype.card_prod,Fintype.card_bool,PhysicalCells.positions,Nat.mul_comm];rfl

theorem leading (p : Input) (t : ℕ) (large : 2≤p.N) (lim : 1000000*(t+1)≤Nat.clog 2 p.N) :
    t*Fintype.card (Position p.F×Bool)≤(18*t+1)*PhysicalCells.P (N:=p.N) (K:=p.k) := by
  rw [p.wires]
  exact OrderedPopulation.leading p.d t p.spin large lim

theorem padded_mass (p : Input) (large : 2≤p.N) (lim : 200000≤Nat.clog 2 p.N) :
    mass p.level≤3840*PhysicalCells.P (N:=p.N) (K:=p.k) := by
  have raw:=OrderedPopulation.density p.d p.k p.spin 1 large (by simpa only [one_mul] using PhysicalCells.copy_scale p.N lim)
  change 1*(2*p.sites)≤(18*1+1)*PhysicalCells.P (N:=p.N) (K:=p.k) at raw
  have whole:=Padded.linear_size p.records p.sites
  change mass p.level≤_ at whole
  have pos:=OrdinaryMenuCore.old_positive (N:=p.N) large
  have h:=p.record_bound large
  omega

theorem lower_clock (p : Input) (large : 2≤p.N) : Nat.clog 2 p.N≤p.level := by
  have towns:=p.large_names large;have used_:=p.used
  exact Nat.clog_mono_right 2 (show p.N≤64*(p.records+2*p.sites+2) by omega)

theorem capacity (p : Input) (t Δ : ℕ) (large : 2≤p.N)
    (enough : 2*(Nat.clog 2 (1024*(2*t^2*Δ)+1)+2)≤Nat.clog 2 p.N) :
    2*t^2*(64^(2*p.ar))^2*Δ≤Fintype.card (Position p.F×Bool) := by
  let E:=Nat.clog 2 (1024*(2*t^2*Δ)+1)
  let Z:=2*t^2*Δ
  have rec_:=p.record_bound large
  have used_:=p.used
  have towns:=p.large_names large
  have lim:=p.lower_clock large
  have upper:2^p.level<128*(p.records+2*p.sites+2):=(PermissionUniversalSchedule.sizes p.records p.sites).2.2
  have base_:2^p.level≤512*(2*p.sites):=by omega
  have fee:1024*Z≤2^E:=(Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
  have exp_:E+24*p.ar≤p.level:=by change 2*(E+2)≤Nat.clog 2 p.N at enough;unfold ar;omega
  have pay:2^E*2^(24*p.ar)≤512*(2*p.sites):=by rw [←pow_add];exact (Nat.pow_le_pow_right (by decide) exp_).trans base_
  have bill:=(Nat.mul_le_mul_right (2^(24*p.ar)) fee).trans pay
  rw [p.wires,OrdinaryMenuCore.cells_power,show 2*t^2*2^(24*p.ar)*Δ=Z*2^(24*p.ar) from Nat.mul_right_comm ..]
  rw [Nat.mul_assoc] at bill
  omega

end Input
end Paper7.OrdinaryMenuPublic.OrderedExtents
#print axioms Paper7.OrdinaryMenuPublic.OrderedExtents.Input.leading
#print axioms Paper7.OrdinaryMenuPublic.OrderedExtents.Input.padded_mass
#print axioms Paper7.OrdinaryMenuPublic.OrderedExtents.Input.capacity
