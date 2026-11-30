import J8R120DirectPrinted
import J9R21ImplicationPublicWorld

/-! The exact J8 full-precision fixed-roster endpoint on the original
four-clone implication family, with its original inlet 4N+1. -/

namespace J9R21Implication
open scoped Polynomial Classical BigOperators
open Polynomial P11FullPacking J6R9Recursive J6R10Repack J6R9PacketScopes
open J6ActiveRun J6R12Blueprint J6R11Blueprint J6R12Integral J1PPrinted
open NativeProbeRing J8Physical J8EndToEnd J8J9Grouped DyadicProbeCompiler
open J6R14SpecializedBox J9R17AllPins J9R13PhysicalTables LiteralPortCompiler
open J7SourceLabels J7PrintedParams J7PrintedParamsGraph J7ToJ8Incidence
open J9R20SameFile J7LiteralGraph J9R15FrozenErasurePhysical

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 14000000
local instance (priority := 10000) fullRosterPublicWorldPage (a b : ℕ) :
    DecidableEq (Page a b (Fin 64)) := fun x y => Classical.propDecidable (x=y)

variable {Pair H : Type} [Fintype Pair] [Fintype H]
variable (ends : H×Bool≃Pin Pair×Fin 3)
local notation "N" => Fintype.card (Pin Pair)
local notation "R" => Subdivision Pair (OrdinaryRow Pair H)
local notation "M" => Fintype.card (J8Physical.Wire R)
local notation "s₀" => sourceSize N
local notation "u₀" => stepU (Nat.clog 2 (sourceSize (Fintype.card (Pin Pair)))) 0
local notation "a₀" => stepA (Nat.clog 2 (sourceSize (Fintype.card (Pin Pair)))) 0
local notation "L" => ((2:ℕ)^a₀)
local notation "created" => (4*N+1)
variable (f : ℤ[X]) (ell : ℕ)
local notation "S₀" => printedParams (f:=f) (ell:=ell) s₀
local notation "∆" => sourceDelta s₀
variable {b : ℕ}
variable (G : SourceGeometry ends (stepA (Nat.clog 2 (sourceSize (Fintype.card (Pin Pair)))) 0) b)
local notation "d" => G.layout
local notation "F" => implicationOldTables ends G.layout
local notation "MASK" => (J7SeatPacking.balancedMask (K:=Fin 64) a₀ b)
local notation "ROOT" => orientedRootCall G.layout f ell created (implicationOldTables ends G.layout)
local notation "W" => J9PrintedSchedule.probeCount M L
variable (hf : f.Monic) (hℓ : 0<ell)

/-- Pack the exact statement with the certificate instantiated on the
concrete implication geometry. The first projection is the original
full-roster proposition, not a redefined readout. -/
def literalFullRosterAssertion
    (hF : 0<f.natDegree) (large : 2^(9*131072-1) < sourceSize N)
    (cfg : RootBounds (sourceSize N) 3 f)
    [Fact (Irreducible (residuePoly f))] : {P : Prop // P} := by
  have receipts (sign : Pin Pair→Bool) :=
    four_clone_ready_and_printed_guards ends d F sign f ell created large cfg
  let seed := receipts (fun _=>false)
  let ha := seed.2.2.1
  let hu := seed.2.2.2.1
  let huM := seed.2.2.2.2.1
  let he := seed.2.2.2.2.2.1
  let hL := seed.2.2.2.2.2.2.1
  let hCube := seed.2.2.2.2.2.2.2
  let ready (sign : Pin Pair→Bool) := (receipts sign).2.1
  let stable (sign : Pin Pair→Bool) := (receipts sign).1
  let i₀ := (Fin.mk 0 ha : Fin a₀)
  have hw : M=24*N :=
    (Fintype.card_congr (G.layout.column.trans (colWire (column ends cycle)))).trans
      (actual_incidence ends).1
  have hM : 0<M := hu.trans_le huM
  have birthBudget : created≤M := by omega
  exact ⟨_,fixed_printed_full_roster_decodes_all_signs s₀ 3 b f ell created d F ha hu huM
    ready hf MASK G.wordsR G.wordsC G.declared G.budget cfg stable hF hℓ (by positivity)
    G.endpoint he (by omega) (G.rowHead i₀ rfl) (G.colHead i₀ rfl) G.off
    (implication_tables_locally_satisfiable ends d) hCube G.capacity birthBudget⟩

theorem implication_full_roster_world
    (hF : 0<f.natDegree) (large : 2^(9*131072-1) < sourceSize N)
    (cfg : RootBounds (sourceSize N) 3 f)
    [Fact (Irreducible (residuePoly f))] :
    (literalFullRosterAssertion ends f ell G hf hℓ hF large cfg).1 :=
  (literalFullRosterAssertion ends f ell G hf hℓ hF large cfg).2

/-- A genuine simple cubic graph supplies the same printed support for
all signs. This certifies the finite completed-slot address count, not
a cost bound for acquiring the individual replies. -/
theorem cubic_graph_implication_fixed_full_J8
    {V : Type} [LinearOrder V] [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (cubic : Cubic B) (f : ℤ[X]) (ell : ℕ)
    (hf : f.Monic) (hℓ : 0<ell)
    (cfg : RootBounds (sourceSize (Fintype.card (Pin (Edge B)))) 3 f)
    [Fact (Irreducible (residuePoly f))] :
    let range := root_bounds_force_j9_range _ f cfg
    ∃ copies : ℕ,
      ∃ geom : SourceGeometry (atlas B cubic)
        (stepA (Nat.clog 2 (sourceSize (Fintype.card (Pin (Edge B))))) 0) copies,
          (literalFullRosterAssertion (atlas B cubic) f ell geom hf hℓ range.1 range.2 cfg).1 := by
  have range := root_bounds_force_j9_range _ f cfg
  obtain ⟨b,⟨G⟩⟩ := original_source_geometry_at_printed_root (atlas B cubic) range.2
  exact ⟨b,G,implication_full_roster_world (atlas B cubic) f ell G hf hℓ range.1 range.2 cfg⟩

#print axioms literalFullRosterAssertion
#print axioms implication_full_roster_world
#print axioms cubic_graph_implication_fixed_full_J8
end
end J9R21Implication

