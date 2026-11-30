import Paper7.OrdinaryMenuOrderedCompletion
import Paper7.OrdinaryMenuPaddedOwnedCosts
import Paper7.OrdinaryMenuPaddedOwnedRates

/-! Mixed scalar/jet lower bounds on the actual chronological completed
CNF. The witness is constructed from the genuine MAIN printer and D
chooser; its common restriction and quantitative margins are not premises
left to an algorithm using this source. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedPrices
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts
open OrdinaryMenuCore OrdinaryMenuCore.Padded OrderedExtents OrderedMain OrderedJoint OrderedCompletion
open RouteBias SourceUnions HeavyWords Finset Filter
open scoped Classical BigOperators Topology
attribute [local irreducible] OrderedExtents.Input.F
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

structure Witness (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k → Bool) where
  large : 2≤p.N
  sites : 0<(ids p.F fixed).n
  groups : 0<mainGroups (names p k)
  chosen : TwoLayouts.Choice (TwoPrinted.fit p.N) (OrderedMain.owner p fixed sites groups)
    (appendixOwner p) (margins p.N 3840)
  coordinates : Fintype.card (Coordinates (mainCoordinates (names p k)-1) (depthIndex p))≤
    40*Nat.clog 2 p.N
  scale : ∀c : Coordinates (mainCoordinates (names p k)-1) (depthIndex p),
    p.N≤30720000*margins p.N 3840 c*(3840*RouteBias.width c).sqrt

theorem completed : ∃n₀ : ℕ,∀p : OrderedExtents.Input,n₀≤p.N→
    ∀(k : ℕ)(name : Fin k≃Extra p),Nonempty (Witness p (fixedSigns p name)) := by
  obtain ⟨D,o,A,e,n₀,printed⟩ := OrderedCompletion.printed_complete
  refine ⟨max 2 n₀,?_⟩
  intro p large k name
  obtain ⟨_,_,_,sites,groups,t,clock,returned,z,_,coordinates,scale,_⟩ :=
    printed p (by omega) k name
  exact ⟨⟨by omega,sites,groups,z,coordinates,scale⟩⟩

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k → Bool)
  (w : Witness p fixed)
local instance : Nonempty (Fin (mainGroups (names p k))) :=
  Fin.pos_iff_nonempty.mp w.groups

variable {d b : ℕ} {R L F : Type} [CommRing R] [Field L] [Field F]
  (J : Fin b → ℕ) (D : Fin d → OwnedReadout.Scalar (OrderedJoint.appendixOwner p) L)
  (M : (j : Fin b) → OwnedReadout.Jet (OrderedMain.owner p fixed w.sites w.groups) L (J j))
  (φ : R →+* L) (ψ : R →+* F) (inj : Function.Injective φ)
  (out : (Port p.N p.k → Bool) → R)

include w inj in
theorem parity (two : (2:F)=0)
    (sums : ∀x,φ (out x)=(∑i,OwnedReadout.scalarValue (OrderedJoint.appendixOwner p) (D i) x)+
      ∑j,OwnedReadout.jetValue (OrderedMain.owner p fixed w.sites w.groups) (M j) x)
    (accurate : ∀x,ψ (out x)=(OrderedCount.answer p fixed x:F)) :
    1≤OwnedReadout.price p.N (mainCoordinates (names p k)-1) (depthIndex p) d J ∧
      2^logarithmicMargin p.N≤d+∑j,J j := by
  have lower := (OwnedReadout.price_on_choice (OrderedMain.owner p fixed w.sites w.groups) (OrderedJoint.appendixOwner p) w.chosen J D M
    (OrderedCount.answer p fixed) (OrderedCount.count p fixed) φ ψ inj out sums w.large).1 two accurate
  exact ⟨lower,OwnedReadout.price_total J w.scale w.coordinates lower⟩

include w inj in
theorem promise
    (sums : ∀x,φ (out x)=(∑i,OwnedReadout.scalarValue (OrderedJoint.appendixOwner p) (D i) x)+
      ∑j,OwnedReadout.jetValue (OrderedMain.owner p fixed w.sites w.groups) (M j) x)
    (accurate : ∀x,OrderedCount.answer p fixed x≤1→ψ (out x)=(OrderedCount.answer p fixed x:F)) :
    1/((p.N/6:ℕ)+1:ℚ)≤OwnedReadout.price p.N (mainCoordinates (names p k)-1) (depthIndex p) d J ∧
      2^logarithmicMargin p.N≤(p.N/6+1)*(d+∑j,J j) := by
  have lower := (OwnedReadout.price_on_choice (OrderedMain.owner p fixed w.sites w.groups) (OrderedJoint.appendixOwner p) w.chosen J D M
    (OrderedCount.answer p fixed) (OrderedCount.count p fixed) φ ψ inj out sums w.large).2 accurate
  exact ⟨lower,OwnedReadout.promise_total J w.scale w.coordinates lower⟩

include w inj in
theorem integral_error (two : (2:F)=0)
    (error : ∀x,∃e : R,
      ((∑i,OwnedReadout.scalarValue (OrderedJoint.appendixOwner p) (D i) x)+∑j,OwnedReadout.jetValue (OrderedMain.owner p fixed w.sites w.groups) (M j) x)-
        φ (out x)=φ (2*e))
    (accurate : ∀x,ψ (out x)=(OrderedCount.answer p fixed x:F)) :
    1≤OwnedReadout.price p.N (mainCoordinates (names p k)-1) (depthIndex p) d J ∧
      2^logarithmicMargin p.N≤d+∑j,J j := by
  have lower := OwnedReadout.price_mod_two (OrderedMain.owner p fixed w.sites w.groups) (OrderedJoint.appendixOwner p) w.chosen J D M
    (OrderedCount.answer p fixed) (OrderedCount.count p fixed) φ ψ inj out w.large two error accurate
  exact ⟨lower,OwnedReadout.price_total J w.scale w.coordinates lower⟩

theorem explicit_rate : ∃n₀ : ℕ,∀N : ℕ,n₀≤N→∀C : ℕ,
    2^logarithmicMargin N≤C→
      (2:ℝ)^((N:ℝ)/(96337920000*Real.sqrt (Real.logb 2 N)))≤C :=
  eventually_atTop.mp real_exponential_rate

end Paper7.OrdinaryMenuPublic.OrderedPrices
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrices.completed
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrices.parity
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrices.promise
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrices.integral_error
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrices.explicit_rate
