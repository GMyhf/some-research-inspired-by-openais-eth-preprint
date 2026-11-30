import CP131.ActualDivision
import Paper7.AlgebraPermissionPeakPrinted
import Paper7.AlgebraPermissionMixedPrecision

namespace CP131.ActualDivision

open Paper7 Paper7.FinitePrecision Paper7.PermissionMixedModels Paper7.PermissionMixedSource
open Paper7.CopyCuts Paper7.TwoPrinted Paper7.TwoLayouts Paper7.RouteBias
open Paper7.PermissionPeakBudget Paper7.PermissionPeakPrinted
open Filter
open scoped Classical BigOperators Topology

/-- The actual public contract of one full-box unconditional receiver.
`safe` refers only to arithmetic operations executed on the declared box. -/
structure Receiver (X Y : Type) where
  h : ℕ
  side : Fin h → ℕ
  message : X → Box side
  p : ℕ
  positive : 0 < p
  schedule : List ℕ
  code : DAG Y (Names (Fin h)) schedule p
  safe : ∀ y (s : Box side), code.Safe y (readBox s)

/-- A record with zero physical receiver coordinates has no actual calls.
Keep its phase count but assign zero to each empty phase. -/
noncomputable def Receiver.caps {X Y} (r : Receiver X Y) : List ℕ :=
  if Nonempty Y then r.code.actualCaps else List.replicate r.schedule.length 0

theorem Receiver.phase_count {X Y} (r : Receiver X Y) : r.caps.length = r.schedule.length := by
  by_cases live : Nonempty Y <;> simp [caps, live, DAG.same_phases]

def Receiver.output {X Y} (r : Receiver X Y) (x : X) (y : Y) : Word r.p :=
  r.code.eval y (readBox (r.message x))

noncomputable def Receiver.capacity {X Y} (r : Receiver X Y) : ℕ :=
  Fintype.card (ReceiverCells.Feature r.side (depthOfSchedule r.caps) r.p)

theorem Receiver.represents {X Y} [Fintype X] [Fintype Y] (r : Receiver X Y) :
    Represents (ints r.p) (Int.castRingHom ℚ) r.output r.capacity := by
  apply Paper7.PermissionMixedModels.full r.message (fun s y => r.code.eval y (readBox s))
  intro y
  simpa [caps, show Nonempty Y from ⟨y⟩] using r.code.recertify y (r.safe y)

theorem Receiver.profile {X Y} (r : Receiver X Y) (B : ℕ) : Model r.capacity r.h r.p r.caps B :=
  .full r.side r.positive le_rfl

def Receiver.Hit {X Y} (r : Receiver X Y) (a : ℕ) (x : X) (y : Y) : Prop :=
  ∃ e ∈ r.code.trace y (readBox (r.message x)), e.exponent = a ∧ 0 < e.width ∧ e.Legal ∧
    r.code.run y (readBox (r.message x)) = some (r.output x y, r.code.trace y (readBox (r.message x)))

theorem Receiver.actual_hit {X Y} (r : Receiver X Y) {a : ℕ} (mem : a ∈ r.caps) (pos : 0 < a) :
    Nonempty Y ∧ ∀ x y, r.Hit a x y := by
  by_cases live : Nonempty Y
  · refine ⟨live, ?_⟩
    intro x y
    have used : a ∈ r.code.actualCaps := by simpa [caps, live] using mem
    obtain ⟨ev, visited, exp, positive⟩ := r.code.attains y (readBox (r.message x)) used pos
    exact ⟨ev, visited, exp, positive, r.code.trace_legal y _ (r.safe y _) ev visited,
      r.code.run_of_safe y _ (r.safe y _)⟩
  · have z : a = 0 := (by simpa [caps, live] using mem : r.schedule ≠ [] ∧ a = 0).2
    omega

/-- The exact public row and the frozen parity-safe combined-error contract
can each be applied to the same chosen integer representatives. -/
def Recoverable {X R L T : Type} [CommRing R] [Field L] [Field T]
    (φ : R →+* L) (_ψ : R →+* T) (out : X → R) (row : X → L) : Prop :=
  (∀ x, φ (out x) = row x) ∨ ((2 : T) = 0 ∧ ∀ x, ∃ e : R, row x - φ (out x) = φ (2 * e))

theorem Recoverable.reconstruct {X R L T : Type} [CommRing R] [Field L] [Field T]
    {φ : R →+* L} {ψ : R →+* T} {out : X → R} {row : X → L} (ok : Recoverable φ ψ out row) :
    ∃ out' : X → R, (∀ x, φ (out' x) = row x) ∧ ∀ x, ψ (out' x) = ψ (out x) := by
  rcases ok with exactRow | ⟨two, error⟩
  · exact ⟨out, exactRow, fun _ => rfl⟩
  · exact PermissionMixedPrecision.cancellation φ ψ two out row error

/-- For the same large exponent, each physical assignment yields a genuine,
legal occurrence in the selected record and an explicit existing output slot. -/
def PhysicalHit {N K : ℕ} {Q J : Type} (C : Q → Port N K → Bool) (q : J → Q) (b : J → ℕ)
    (r : ∀ j, Receiver (ReceiverPhysical.Side C (q j) true)
      (ReceiverPhysical.Side C (q j) false × Fin (b j))) (T : ℕ) : Prop :=
  ∃ j, ∃ a, ∃ i : Fin (b j), a ∈ (r j).caps ∧ 0 < T ∧ T ≤ depthOfSchedule (r j).caps ∧
    2 ^ T ≤ a + 1 ∧ ∀ x : Port N K → Bool,
      (r j).Hit a (fun s => x s.val) ((fun s => x s.val), i)

theorem from_large {N K : ℕ} {Q J : Type} (C : Q → Port N K → Bool) (q : J → Q) (b : J → ℕ)
    (r : ∀ j, Receiver (ReceiverPhysical.Side C (q j) true)
      (ReceiverPhysical.Side C (q j) false × Fin (b j))) {f e H D β} (large : Large f e H D β N (fun j => (r j).caps)) :
    PhysicalHit C q b r (N / divisor f e H D β N) := by
  obtain ⟨j, a, mem, pos, depth, pow⟩ := large
  have two : 2 ≤ 2 ^ (N / divisor f e H D β N) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) pos
  have hit := (r j).actual_hit mem (by omega)
  obtain ⟨y⟩ := hit.1
  exact ⟨j, a, y.2, mem, pos, depth, pow, fun x => hit.2 _ _⟩

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local instance (N : ℕ) : Nonempty (Fin (PhysicalCells.printedK N)) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

/-- Frozen physical construction with every `Represents` and `Model` hypothesis
instantiated from actual full-box receivers, at their measured cap histories.
The same chosen `M` occurs in the red-word identity and every public row. -/
theorem physical (many : 22 ≤ Fintype.card A) (f e H D β : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ (u v : ℕ) (root : Fin N) (seed : Pins N → Bool) (g : Layouts u v A root seed), MainLoad g →
    ∀ Δ, 2 * (cellCount v)^2 * Δ ≤ wires root seed → Collision g Δ →
    ∃ z : Choice (TwoPrinted.fit N) (mainOwner g) (appendixOwner g) (gap N),
    ∀ {J L R T : Type} [Fintype J] [Field L] [CommRing R] [Field T]
      (q : J → Coordinates u v) (b : J → ℕ)
      (r : ∀ j, Receiver (ReceiverPhysical.Side (TwoReadouts.cuts g z) (q j) true)
        (ReceiverPhysical.Side (TwoReadouts.cuts g z) (q j) false × Fin (b j)))
      (join : ∀ _ : J, ℚ →+* L) (weight : ∀ j, Fin (b j) → L),
      Fintype.card J ≤ N^f → (∀ j, (r j).h ≤ H * (Nat.clog 2 N)^β) →
      (∀ j, (r j).p ≤ N^e) → (∀ j, (r j).schedule.length ≤ D) →
      ∃ M : Data (C := TwoReadouts.cuts g z) q b (fun _ => ℤ),
        (∀ j x y, ints (r j).p (M j x y) = (r j).output x y) ∧
      ∀ (φ : R →+* L) (ψ : R →+* T), Function.Injective φ → ∀ out : (Ports N → Bool) → R,
        Recoverable φ ψ out (line q b (fun _ => ℤ) (fun _ => ℚ) (fun _ => Int.castRingHom ℚ) join weight M) →
        (∀ x, countCNF root x ≤ 1 → ψ (out x) = (countCNF root x : T)) →
        PhysicalHit (TwoReadouts.cuts g z) q b r (N / divisor f e H D β N) := by
  filter_upwards [PermissionPeakPrinted.physical many f e H D β] with N printed
  intro u v root seed g loaded Δ room collision
  obtain ⟨z, measure⟩ := printed u v root seed g loaded Δ room collision
  refine ⟨z, ?_⟩
  intro J L R T _ _ _ _ q b r join weight number dimensions precision stages
  obtain ⟨M, correct, bound⟩ := measure (R := R) (H' := T) q b (fun j => (r j).capacity)
    (fun j => (r j).h) (fun j => (r j).p) (fun j => (r j).caps)
    (fun _ => ℤ) (fun j => Word (r j).p) (fun _ => ℚ) (fun j => ints (r j).p)
    (fun _ => Int.castRingHom ℚ) join (fun j => (r j).output) (fun j => (r j).represents) weight
    number dimensions precision (fun j => (r j).phase_count.trans_le (stages j))
    (fun j => (r j).profile _)
  refine ⟨M, correct, ?_⟩
  intro φ ψ injective out recover accurate
  obtain ⟨out', row, same⟩ := recover.reconstruct
  apply from_large _ q b r
  exact bound φ ψ injective out' row (fun x hx => (same x).trans (accurate x hx))

#print axioms Receiver.represents
#print axioms Receiver.profile
#print axioms Receiver.actual_hit
#print axioms Recoverable.reconstruct
#print axioms from_large
#print axioms physical

end CP131.ActualDivision
