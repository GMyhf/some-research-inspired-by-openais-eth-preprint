import Paper7.AlgebraActiveCells
import Paper7.AlgebraPrintedWidths
import Paper7.AlgebraTwoPrices

/-! The two public owner maps are read on the same immutable occurrence-cloned
Hamiltonian CNF. MAIN owns a positive sign at its unit clause. Appendix D
owns it at the clause endpoint of the doubled incidence, and reads only its
retained coordinates. The full root collision estimate is the input. -/

namespace Paper7.TwoPrinted

open DefinitionalCNF CNFCloning OccurrenceCycle HCPermissions OrdinaryPermissions HeavyWords
open SourceUnions RouteBias TwoSchedule TwoLayouts CopyCuts Filter
open scoped BigOperators Classical Topology

abbrev Pins (N : ℕ) := HCPermissions.P (K := PhysicalCells.printedK N) (HCSwitch.loopless N)
abbrev Ports (N : ℕ) := Port N (PhysicalCells.printedK N)
noncomputable abbrev Host {N : ℕ} (root : Fin N) (seed : Pins N → Bool) := PhysicalCells.F root seed
noncomputable abbrev Variables {N : ℕ} (root : Fin N) :=
  OccurrenceCycle.Copy (HCPermissions.template (K := PhysicalCells.printedK N) (HCSwitch.loopless N) root)
abbrev DWord (v : ℕ) := Fin (2 * (v + 1)) → Fin 64
abbrev DOrder (v : ℕ) := Fin (v + 1) ⊕ Fin (v + 1) ≃ Fin (2 * (v + 1))

local instance (N : ℕ) : Nonempty (Fin (PhysicalCells.printedK N)) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

structure Layouts (u v : ℕ) (A : Type) {N : ℕ} (root : Fin N) (seed : Pins N → Bool) where
  variableLabel : Variables root → Word u A
  clauseLabel : Fin (Host root seed).length → Word u A
  oldLabel : SourceFormula.Nodes (Host root seed) → DWord v
  subdivisionLabel : Position (Host root seed) → DWord v
  activeOrder : DOrder v

variable {N u v : ℕ} {A : Type} {root : Fin N} {seed : Pins N → Bool}
variable (g : Layouts u v A root seed)

noncomputable def mainCell (p : Position (Host root seed)) : Word u A × Word u A :=
  (g.clauseLabel p.1, g.variableLabel (CNFCloning.owner _ p))

noncomputable def fullCell (p : Position (Host root seed) × Bool) : DWord v × DWord v :=
  (g.oldLabel (SourceFormula.sideOwner _ p), g.subdivisionLabel p.1)

def active (word : DWord v) : Word v (Fin 64) := fun i => word (g.activeOrder (.inl i))

noncomputable def liveCell (p : Position (Host root seed) × Bool) : Word v (Fin 64) × Word v (Fin 64) :=
  (active g (fullCell g p).1, active g (fullCell g p).2)

noncomputable abbrev mainOwner := mainWord root seed (mainCell g)
noncomputable abbrev appendixOwner := appendixWord root seed (liveCell g)

theorem pin_owners (p : Ports N) :
    mainOwner g p = g.clauseLabel (PhysicalCells.inPos root seed p).1 ∧
    appendixOwner g p = active g (g.oldLabel (.inr (PhysicalCells.inPos root seed p).1)) := ⟨rfl, rfl⟩

def signs (x : Ports N → Bool) : Pins N → Bool := bits (fun _ => true) (fun e j => x (e, j))

theorem fixed_host (root : Fin N) (seed : Pins N → Bool) (x : Ports N → Bool) :
    incidences (Host root seed) = incidences (Host root (signs x)) :=
  HCPermissions.invariant _ root seed (signs x)

noncomputable abbrev models (root : Fin N) (x : Ports N → Bool) :=
  Fintype.card (OrdinaryPermissions.model (Host root (signs x)))

variable [Fintype A] [DecidableEq A] [Nonempty A]

def MainLoad : Prop := ∀ w z, (Fintype.card A ^ (u + 1)) ^ 2 * size (mainCell g) (w, z)
  ≤ 2 * lengthSum (Host root seed)

noncomputable abbrev wires (root : Fin N) (seed : Pins N → Bool) := Fintype.card (Position (Host root seed) × Bool)
abbrev cellCount (v : ℕ) := Fintype.card (DWord v × DWord v)

def Collision (Δ : ℕ) : Prop := ∀ z,
  ((size (fullCell g) z : ℚ) - (wires root seed : ℚ) / cellCount v) ^ 2 ≤ 2 * wires root seed * Δ

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem live_load (Δ : ℕ) (room : 2 * (cellCount v) ^ 2 * Δ ≤ wires root seed)
    (collision : Collision g Δ) (w z : Word v (Fin 64)) :
    (64 ^ (v + 1)) ^ 2 * size (liveCell g) (w, z) ≤ 2 * wires root seed := by
  let split := ActiveCells.coordinates (A := Fin 64) g.activeOrder
  have h := ActiveCells.active_pairs split (fullCell g) Δ room collision (w, z)
  simpa only [Fintype.card_fun, Fintype.card_fin] using h

def Ready (N : ℕ) := 200000 ≤ Nat.clog 2 N ∧ 12 ≤ N ∧
  ∀ Q, Q ≤ 16 + 8 * Nat.clog 2 N → threshold Q ≤ N / 6

def fit (N : ℕ) : 6 * (N / 6) ≤ N := Nat.mul_div_le N 6
def gap (N : ℕ) {u v : ℕ} (q : Coordinates u v) := margin (N / 6) (width q)

omit [Nonempty A] in
theorem finite_room (ready : Ready N) (main : MainLoad g) (many : 22 ≤ Fintype.card A)
    (Δ : ℕ) (room : 2 * (cellCount v) ^ 2 * Δ ≤ wires root seed) (collision : Collision g Δ) :
    threshold (Fintype.card (Coordinates u v)) ≤ N / 6 := by
  have large : 2 ≤ N := by have := ready.2.1; omega
  have arc : 0 < Fintype.card (Edge N) := by
    rw [edge_card]; exact Nat.mul_pos (by omega) (by omega)
  letI := Fintype.card_pos_iff.mp arc
  letI : Nonempty (Position (Host root seed)) := ⟨PhysicalCells.inPos root seed (Classical.arbitrary _)⟩
  have dense : 2 * lengthSum (Host root seed) ≤ 19 * PhysicalCells.P (N := N) (K := PhysicalCells.printedK N) :=
    PhysicalCells.printed_density root seed ready.1
  have mw := PrintedWidths.occupied_width (by omega : 2 ≤ Fintype.card A) (mainCell g) main
  have dw := PrintedWidths.occupied_width (A := Fin 64) (M := wires root seed) (by decide)
    (liveCell g) (by simpa only [Fintype.card_fin] using live_load g Δ room collision)
  have m := PrintedWidths.log_width large (w := u + 1) (mw.trans (by omega))
  have w : wires root seed = lengthSum (Host root seed) * 2 := by
    rw [wires, Fintype.card_prod, Fintype.card_bool, PhysicalCells.positions]
  have d := PrintedWidths.log_width large (w := v + 1) (dw.trans (by rw [w]; omega))
  apply ready.2.2
  simp only [Coordinates, Fintype.card_sum, Fintype.card_fin]
  omega

theorem source (ready : Ready N) (main : MainLoad g) (many : 22 ≤ Fintype.card A)
    (Δ : ℕ) (room : 2 * (cellCount v) ^ 2 * Δ ≤ wires root seed) (collision : Collision g Δ) :
    Nonempty (Choice (fit N) (mainOwner g) (appendixOwner g) (gap N)) ∧
      ∀ q : Coordinates u v, N ≤ 30720000 * gap N q * (width q).sqrt := by
  have enough := finite_room g ready main many Δ room collision
  have bounds (q : Coordinates u v) := TwoSchedule.ready (route q).1 (route q).2 enough
  refine ⟨TwoLayouts.source root seed (mainCell g) (liveCell g) (by have := ready.2.1; omega) (fit N)
    main (by simpa only [Fintype.card_fin] using live_load g Δ room collision)
    (PhysicalCells.printed_density root seed ready.1) many (by decide) (gap N)
    (fun q => (bounds q).1) (fun q => (bounds q).2.1) (fun q => (bounds q).2.2.1), ?_⟩
  exact fun q => original_scale ready.2.1 (route q).1 (route q).2 enough

theorem eventually_source (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (many : 22 ≤ Fintype.card A) :
    ∀ᶠ N : ℕ in atTop, ∀ (u v : ℕ) (root : Fin N) (seed : Pins N → Bool) (g : Layouts u v A root seed),
      MainLoad g → ∀ Δ, 2 * (cellCount v) ^ 2 * Δ ≤ wires root seed → Collision g Δ →
      Nonempty (Choice (fit N) (mainOwner g) (appendixOwner g) (gap N)) ∧
      ∀ q : Coordinates u v, N ≤ 30720000 * gap N q * (width q).sqrt := by
  filter_upwards [PrintedWidths.eventual] with N ready
  exact fun _ _ _ _ g main Δ room coll => source g ready main many Δ room coll

omit [Fintype A] [Nonempty A] in
theorem restricted_models (z : Choice (fit N) (mainOwner g) (appendixOwner g) (gap N))
    (large : 2 ≤ N) (b : Fin (N / 6) → Bool → Bool) :
    models root (WordRestriction.assignment (SixPorts.source (fit N) z.labels z.copies) b)
      = ∏ i, ((b i false).toNat + (b i true).toNat) :=
  SixSwitch.ordinary (SixPorts.rep (fit N) z.labels z.copies) root large (fit N) z.labels b

#print axioms pin_owners
#print axioms fixed_host
#print axioms live_load
#print axioms finite_room
#print axioms eventually_source
#print axioms restricted_models

end Paper7.TwoPrinted
