import Paper7.OrdinaryMenuBoundaryRanks
import Paper7.OrdinaryMenuBoundaryIntegral
import Paper7.OrdinaryMenuBoundarySchedule

/-! The named, positive-only boundary construction on every sufficiently
large bounded-occurrence width-three formula of dim₀ common incidence shape. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Scheduled
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula SourceSeats SourceHost
open NativeNetwork NativePackets ModeLabels OrdinaryMenuCore.Padded OrdinaryMenuThreshold.CountSchedule
open scoped Classical
set_option maxHeartbeats 500000
attribute [local irreducible] NamedD.oldLabel NamedD.subdivisionLabel Boundary.placement
  OrdinaryMenuPublic.row SourceHost.colWord OrdinaryMenuThreshold.CountSchedule.size
variable {X R : Type} [Fintype X] [DecidableEq X] [CommRing R]
structure Source (X : Type) [Fintype X] [DecidableEq X] where
  F : CNF X
  vars : Order X
  ports : Order (Position F)
  D : ℕ
  wide : 3≤D
  occ : ∀x,occurrences F x≤D
  wid : ∀c∈F,c.length≤3
  big : SourceSchedule.cutoff D≤level F

section Arithmetic
variable (F:CNF X) (D:ℕ) (big:SourceSchedule.cutoff D≤level F)
local notation "k₀" => level F
local notation "dim₀" => dim F
local notation "copies₀" => SourceSchedule.copies k₀
include big in
omit [DecidableEq X] in
theorem weaker (i : Fin dim₀) :
    SourceSchedule.physical k₀/(4*64^2*2^dim₀)≤64^(dim₀-1)*64^dim₀*copies₀ := by
  have full := Schedule.full_power F D big
  have decomp := SourceSeats.strong_total (r:=64) (b:=copies₀) i
  have ratio : SourceSchedule.physical k₀/(4*64^2*2^dim₀)≤(SourceSchedule.physical k₀/(4*2^dim₀))/64 := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_left _ (by positivity)
    have : 4*(2^dim₀)*64≤4*64^2*(2^dim₀) := by ring_nf;omega
    exact this
  rw [full,←decomp,Nat.mul_div_cancel_left _ (by decide)] at ratio
  exact ratio

end Arithmetic

namespace Source
variable (s:Source X)
abbrev level_ := level s.F
abbrev dim_ := dim s.F
abbrev copies_ := SourceSchedule.copies s.level_
abbrev rows : Nodes s.F→Word s.dim_ 64 := NamedD.oldLabel s.F s.vars s.ports s.dim_
abbrev cols : Position s.F→Word s.dim_ 64 := NamedD.subdivisionLabel s.F s.vars s.ports s.dim_
theorem active : 0<s.dim_ := (SourceSchedule.room s.big).1
theorem fits (x y:Word s.dim_ 64) : 16*oldLoad (sideOwner s.F) s.rows s.cols x y<SourceSeats.height s.dim_ s.copies_ :=
  Schedule.scarcity s.F s.vars s.ports s.D s.wide s.occ s.wid s.big x y
variable (T:OrdinaryMenu.Tensors (sideOwner s.F) R)
abbrev network : Net R := SourceSeats.host (R:=R) (U:=Position s.F) (V:=Nodes s.F) (a:=s.dim_) (r:=64)
  (sideOwner s.F) s.rows s.cols T s.copies_
def numbering : Seat s.dim_ 64 s.copies_≃(s.network T).E :=
  Boundary.placement (b:=s.copies_) (sideOwner s.F) s.rows s.cols s.ports s.active s.fits
def chart : Packing (s.network T) s.dim_ (pages s.dim_ 64 s.copies_) :=
  pack (R:=R) (a:=s.dim_) (r:=64) (b:=s.copies_) (s.network T) (s.numbering T)
def rowWord : (s.network T).V→Word s.dim_ 64 :=
  OrdinaryMenuPublic.row (sideOwner s.F) s.rows s.cols (SourceSeats.height s.dim_ s.copies_)
def colWord : (s.network T).W→Word s.dim_ 64 :=
  SourceHost.colWord (sideOwner s.F) s.rows s.cols (SourceSeats.height s.dim_ s.copies_)
theorem labels (e:Seat s.dim_ 64 s.copies_) :
    (s.rowWord T ((s.network T).left (s.numbering T e)),s.colWord T ((s.network T).right (s.numbering T e)))=cell e :=
  Boundary.labels (b:=s.copies_) (sideOwner s.F) s.rows s.cols s.ports s.active s.fits e
theorem positive (q:Cell s.dim_ 64) (j:Fin s.copies_) (b:Bool) :
    Positive (s.network T) (s.numbering T ((q,(j,0)),extreme s.dim_ b)) :=
  Boundary.positive (b:=s.copies_) (sideOwner s.F) s.rows s.cols s.ports s.active s.fits T q j b
def owned (i:Fin s.dim_) : Ownership (s.chart T) i.val 64 :=
  SourceSeats.owners (R:=R) (a:=s.dim_) (r:=64) (b:=s.copies_) (s.network T) (s.numbering T)
    (s.rowWord T) (s.colWord T) (s.labels T) i
end Source
variable (s:Source X) (T:OrdinaryMenu.Tensors (sideOwner s.F) R)
variable (φ : TruncatedProbeMenu.Base→+*R) (i : Fin s.dim_) (t : FinitePrecision.Word (s.dim_+1))
  (live : Active i.val t)
include φ live in
theorem group {j : ℕ} (z : R) (β : SelectedRows.Address (symbols (r:=64) (b:=s.copies_) i) i.val j) (g : Fin 64) :
    (2:R)^(SourceSchedule.physical s.level_/(4*64^2*2^s.dim_))∣NativeNetwork.contraction (R:=R)
      (SelectedRecurrence.childNet (N:=s.network T) (R:=R) (B:=pages s.dim_ 64 s.copies_)
        (symbols (r:=64) (b:=s.copies_) i) i.isLt t z (s.chart T) (s.owned T i) β g) :=
  (pow_dvd_pow (2:R) (weaker s.F s.D s.big i)).trans
    (each_child (s.network T) (s.numbering T) (s.rowWord T) (s.colWord T) (s.labels T) (s.positive T) φ i t live z β g)

include φ live in
theorem polynomial (j : ℕ) : (2:R)^(SourceSchedule.physical s.level_/(4*2^s.dim_))∣
    (NativeLocalDeformation.polynomial (R:=R) (N:=s.network T) (s.chart T) t).coeff j := by
  rw [Schedule.full_power s.F s.D s.big]
  exact SourceSeats.Boundary.coefficient (s.network T) (s.numbering T) (s.rowWord T) (s.colWord T)
    (s.labels T) (s.positive T) φ i t live j

theorem all_inputs : NativeNetwork.contraction (R:=R) (s.network T)=
    NativeNetwork.contraction (R:=R) (SourceHost.subdivide (R:=R) (U:=Position s.F) (V:=Nodes s.F) (sideOwner s.F) T) :=
  SourceHost.same_count (R:=R) (U:=Position s.F) (V:=Nodes s.F) (sideOwner s.F)
    s.rows s.cols (SourceSeats.height s.dim_ s.copies_) T

end Paper7.OrdinaryMenuPublic.Boundary.Scheduled
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.group
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.polynomial
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.all_inputs
