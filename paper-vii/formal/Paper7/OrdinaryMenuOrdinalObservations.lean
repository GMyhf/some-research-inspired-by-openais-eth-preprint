import Paper7.OrdinaryMenuPublicChart
import Paper7.OrdinaryMenuCoordinates

/-! All independently readable low residues of the graph-only numbered
packing. The same public directory is used for every old tensor table. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Observations
open SourceSeats SourceFilling SourceHost NativePackets NativeNetwork ModeLabels
open scoped Classical BigOperators
variable {a h : ℕ} {U V R : Type} [Fintype U] [Fintype V] [CommRing R]
abbrev Address (a h : ℕ) (i : Fin a) (k : ℕ) :=
  SelectedRows.Address (symbols (r:=64) (b:=2*OrdinaryMenu.baselineQuarter a h) i) i.val k

inductive Item (a h : ℕ) (R : Type)
  | group (i : Fin a) (t : FinitePrecision.Word (a+1)) (active : Active i.val t)
      (z : R) {k : ℕ} (mode : Address a h i k) (g : Fin 64)
  | products (i : Fin a) (t : FinitePrecision.Word (a+1)) (active : Active i.val t) (z : R)
      {k e : ℕ} (modes : Fin e → Address a h i k) (terms : Finset (Fin e))
      (groups : Finset (Fin 64)) (present : groups.Nonempty)
  | probe (i : Fin a) (t : FinitePrecision.Word (a+1)) (active : Active i.val t) (z : R)
  | jet (i : Fin a) (t : FinitePrecision.Word (a+1)) (active : Active i.val t)
      {m q : ℕ} (points : Fin m → R) (j : Fin q)

abbrev mass (a h : ℕ) := NativePackets.wires (full a (pages a 64 (2*OrdinaryMenu.baselineQuarter a h)))
def power : Item a h R → ℕ
  | .group .. => mass a h/(16*64)
  | .products _ _ _ _ _ _ g _ => g.card*(mass a h/(16*64))
  | .probe .. | .jet .. => mass a h/16

variable (own : U × Bool → V) (l : V → SourceSeats.Word a 64) (c : U → SourceSeats.Word a 64)
  (names : Order U) (ha : 0<a)
  (fit : ∀ u v, adjust (oldLoad own l c u v) ≤ height a (OrdinaryMenu.baselineQuarter a h))
  (T : OrdinaryMenu.Tensors own R)
local notation "F" => OrdinaryMenuPublic.packed own l c T names ha fit
local notation "O" => OrdinaryMenuPublic.owners own l c T names ha fit
abbrev child (i : Fin a) (t : FinitePrecision.Word (a+1)) (z : R) {k : ℕ}
    (mode : Address a h i k) (g : Fin 64) :=
  contraction (SelectedRecurrence.childNet (symbols i) i.isLt t z F (O i) mode g)
abbrev whole (t : FinitePrecision.Word (a+1)) (z : R) : R :=
  deformation (F).P (leftValue F) (rightValue F) (weights (F).P t z)
def value : Item a h R → R
  | .group i t _ z β g => child own l c names ha fit T i t z β g
  | .products i t _ z β terms gs _ =>
    ∑j∈terms, ∏g∈gs, child own l c names ha fit T i t z (β j) g
  | .probe _ t _ z => whole own l c names ha fit T t z
  | .jet _ t _ points j => NativeProbes.retain points (fun v=>whole own l c names ha fit T t (points v)) _ j

set_option maxHeartbeats 1000000 in
theorem divides (φ : TruncatedProbeMenu.Base →+* R) (item : Item a h R) :
    (2:R)^(power item) ∣ value own l c names ha fit T item := by
  cases item with
  | group i t active z mode g =>
    exact OrdinaryMenuPublic.group own l c T names ha fit i t z φ active mode g
  | products i t active z β terms gs present =>
    change (2:R)^(gs.card*(mass a h/(16*64))) ∣ ∑j∈terms,∏g∈gs,_
    apply Finset.dvd_sum
    intro j _
    rw [show gs.card*(mass a h/(16*64))=∑_g∈gs,(mass a h/(16*64)) by simp,
      ←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro g _
    exact OrdinaryMenuPublic.group own l c T names ha fit i t z φ active (β j) g
  | probe i t active z =>
    exact OrdinaryMenuPublic.completed own l c T names ha fit i t z φ active
  | jet i t active points j =>
    change (2:R)^(mass a h/16) ∣ NativeProbes.retain points
      (fun v=>whole own l c names ha fit T t (points v)) _ j
    apply MarkedSeats.jet_power
    intro z
    exact OrdinaryMenuPublic.completed own l c T names ha fit i t (points z) φ active

structure Read (a h : ℕ) (R : Type) [CommRing R] where
  item : Item a h R
  width : ℕ
  coordinate : R →+ FinitePrecision.Word width

abbrev cap (q : Read a h R) := min q.width (power q.item)
abbrev View (a h : ℕ) (R : Type) [CommRing R] := (q : Read a h R) → FinitePrecision.Word (cap q)
def low : View a h R := fun q =>
  FinitePrecision.narrow (min_le_left _ _) (q.coordinate (value own l c names ha fit T q.item))

theorem all_zero (φ : TruncatedProbeMenu.Base →+* R) :
    low own l c names ha fit T=fun _=>0 := by
  funext q
  exact OrdinaryMenuReceiver.coordinate_zero q.coordinate _
    (divides own l c names ha fit T φ q.item) (min_le_left _ _) (min_le_right _ _)

end Paper7.OrdinaryMenuPublic.Observations
#print axioms Paper7.OrdinaryMenuPublic.Observations.divides
#print axioms Paper7.OrdinaryMenuPublic.Observations.all_zero
