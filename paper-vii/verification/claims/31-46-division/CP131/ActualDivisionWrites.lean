import CP131.ActualDivisionPhysical
import CP131.PhysicalWrites

/-! The physically encoded value is the canonical word of the same selected
trace event, down to all binary digits and their presence marks. -/
namespace CP131.ActualDivision

open Paper7 Paper7.WordSimulation.MultiTape Paper7.CircuitLanguages Paper7.ReductionLanguages

/-- Little-endian dense operand, with an explicit bit for every slot. -/
def Event.encoded (e : Event) : Input :=
  ⟨e.exponent + e.width, fun j => e.numerator.val.testBit j.val⟩

def DenseEvent {q k : ℕ} (M : Machine q k 2) (C : Config q k 2) (t : ℕ)
    (i : Fin k) (origin : ℤ) (e : Event) : Prop :=
  (∀ j : Fin (e.exponent + e.width), C.tape i (origin + j.val) 1 = false) ∧
  (∀ (j : Fin (e.exponent + e.width)) (b : Fin 2),
    (run M C t).tape i (origin + j.val) b = Relativized.RawWriter.sourceCell e.encoded (j.val : ℤ) b)

theorem DenseEvent.cost {q k : ℕ} {M : Machine q k 2} {C : Config q k 2} {t : ℕ}
    {i : Fin k} {origin : ℤ} {e : Event} (real : DenseEvent M C t i origin e) : e.exponent + e.width ≤ t :=
  PhysicalWrites.original_dense_encoding_cost M C t i origin e.encoded real.1 (fun j => real.2 j 1)

/-- Select a single executed occurrence first. If just its own numerator is
densely written in a given machine run, its write bound already applies.
No materialization assumption about the other divisions is needed. -/
theorem Receiver.selected_dense_cost {X Y} {r : Receiver X Y} {x : X} {y : Y} {a : ℕ}
    (hit : r.Hit a x y) :
    let tr := r.code.trace y (readBox (r.message x))
    ∃ idx : Fin tr.length, (tr.get idx).exponent = a ∧ 0 < (tr.get idx).width ∧ (tr.get idx).Legal ∧
      ∀ {states tapes} (M : Machine states tapes 2) (C : Config states tapes 2) (t : ℕ)
        (i : Fin tapes) (origin : ℤ), DenseEvent M C t i origin (tr.get idx) → a + 1 ≤ t := by
  obtain ⟨e, mem, exp, positive, legal, _run⟩ := hit
  obtain ⟨idx, eq⟩ := List.mem_iff_get.mp mem
  refine ⟨idx, by simpa only [eq] using exp, by simpa only [eq] using positive,
    by simpa only [eq] using legal, ?_⟩
  intro states tapes M C t i origin dense
  have cost := dense.cost
  rw [eq] at cost
  omega

/-- Caller-supplied physical interface for this exact source call. Positive
width events must each be materialized on a genuinely blank region by time `t`.
The time and location may depend on the particular occurrence. -/
def RealizesTrace {X Y q k} (r : Receiver X Y) (x : X) (y : Y)
    (M : Machine q k 2) (C : Config q k 2) (t : ℕ) : Prop :=
  let tr := r.code.trace y (readBox (r.message x))
  ∀ idx : Fin tr.length, 0 < (tr.get idx).width → ∃ stop ≤ t, ∃ i origin, DenseEvent M C stop i origin (tr.get idx)

theorem Receiver.hit_cost {X Y q k} {r : Receiver X Y} {x : X} {y : Y} {a : ℕ}
    (hit : r.Hit a x y) {M : Machine q k 2} {C : Config q k 2} {t : ℕ} (real : RealizesTrace r x y M C t) :
    let tr := r.code.trace y (readBox (r.message x))
    ∃ idx : Fin tr.length, (tr.get idx).exponent = a ∧ (tr.get idx).Legal ∧
      ∃ stop ≤ t, ∃ i origin, DenseEvent M C stop i origin (tr.get idx) ∧ a + 1 ≤ stop := by
  obtain ⟨e, mem, exp, positive, legal, _run⟩ := hit
  obtain ⟨idx, eq⟩ := List.mem_iff_get.mp mem
  have eq' : (r.code.trace y (readBox (r.message x))).get idx = e := eq
  obtain ⟨stop, atMost, i, origin, material⟩ := real idx (by simpa only [eq'] using positive)
  have cost := material.cost
  rw [eq'] at cost
  exact ⟨idx, by simpa only [eq'] using exp, by simpa only [eq'] using legal, stop, atMost, i, origin, material, by omega⟩

/-- The frozen numerical bound and the physical elapsed time refer to a single
concrete call. The conclusion includes its trace index and actual stop time. -/
theorem physical_write_bound {N K : ℕ} {Q J : Type} {C : Q → CopyCuts.Port N K → Bool}
    {q : J → Q} {b : J → ℕ} {r : ∀ j, Receiver (ReceiverPhysical.Side C (q j) true)
      (ReceiverPhysical.Side C (q j) false × Fin (b j))} {T : ℕ} (hit : PhysicalHit C q b r T) :
    ∃ j, ∃ a, ∃ i : Fin (b j), 0 < T ∧ 2 ^ T ≤ a + 1 ∧
      ∀ (x : CopyCuts.Port N K → Bool) {states tapes} (M : Machine states tapes 2) (cfg : Config states tapes 2) (t : ℕ),
      let sender : ReceiverPhysical.Side C (q j) true := fun s => x s.val
      let recv : ReceiverPhysical.Side C (q j) false × Fin (b j) := (fun s => x s.val, i)
      let tr := (r j).code.trace recv (readBox ((r j).message sender))
      RealizesTrace (r j) sender recv M cfg t →
        ∃ idx : Fin tr.length, (tr.get idx).exponent = a ∧ (tr.get idx).Legal ∧
          ∃ stop ≤ t, ∃ tape origin, DenseEvent M cfg stop tape origin (tr.get idx) ∧ 2 ^ T ≤ stop := by
  obtain ⟨j, a, i, _mem, pos, _depth, bound, actual⟩ := hit
  refine ⟨j, a, i, pos, bound, ?_⟩
  intro x states tapes M cfg t
  dsimp only
  intro real
  obtain ⟨idx, eq, legal, stop, ht, tape, origin, mat, cost⟩ := Receiver.hit_cost (r := r j) (x := fun s => x s.val) (y := ((fun s => x s.val), i)) (actual x) real
  exact ⟨idx, eq, legal, stop, ht, tape, origin, mat, bound.trans cost⟩

#print axioms DenseEvent.cost
#print axioms Receiver.selected_dense_cost
#print axioms Receiver.hit_cost
#print axioms physical_write_bound

end CP131.ActualDivision
