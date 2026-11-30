import Paper7.WordSimulationMachine

/-! Chronological memory semantics and the actual adjacent-record scan used
after sorting by address and unique global time. The scan has one previous
record and performs exactly one local check per active event. -/
namespace Paper7.WordSimulation.MemoryLog

variable {K D : Type} [LinearOrder K] [DecidableEq D]

structure Event (K D : Type) where
  key : K
  time : ℕ
  write : Bool
  word : D
  deriving DecidableEq

abbrev E := Event K D

def accepts (e : E (K := K) (D := D)) (prior : D) : Bool :=
  e.write || decide (e.word = prior)

/-- A successful read reports the stored word. Both writes and successful
reads therefore leave the word recorded on this event at its address. -/
def replay (s : K → D) : List (Event K D) → Bool
  | [] => true
  | e :: es => accepts e (s e.key) && replay (Function.update s e.key e.word) es

def lane (v : D) : List (Event K D) → Bool
  | [] => true
  | e :: es => accepts e v && lane e.word es

def atKey (k : K) (xs : List (Event K D)) := xs.filter fun e => decide (e.key = k)

theorem replay_lanes (s : K → D) (xs : List (Event K D)) :
    replay s xs = true ↔ ∀ k, lane (s k) (atKey k xs) = true := by
  induction xs generalizing s with
  | nil => simp [replay,atKey,lane]
  | cons e es ih =>
    simp only [replay,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,tail⟩ k
      by_cases h : e.key = k
      · subst k
        simpa [atKey,lane,head] using tail e.key
      · simpa [atKey,h,Function.update_of_ne (Ne.symm h)] using tail k
    · intro all
      have atHead := all e.key
      simp only [atKey,List.filter_cons,decide_true,↓reduceIte,lane,Bool.and_eq_true] at atHead
      refine ⟨atHead.1, fun k => ?_⟩
      by_cases h : e.key = k
      · subst k
        simpa [atKey] using atHead.2
      · simpa [atKey,h,Function.update_of_ne (Ne.symm h)] using all k

/-- Structural order on active events. Its stamp coordinate is strict. -/
def Before (a b : Event K D) : Prop :=
  a.key < b.key ∨ a.key = b.key ∧ a.time < b.time

omit [DecidableEq D] in
theorem grouped_lanes (xs ys : List (Event K D))
    (times : xs.Pairwise fun a b => a.time < b.time)
    (order : ys.Pairwise Before) (perm : xs.Perm ys) (k : K) :
    atKey k xs = atKey k ys := by
  apply List.Perm.eq_of_sorted (le := fun a b : Event K D => a.time < b.time)
  · intro a b _ _ h j
    exact (Nat.lt_asymm h j).elim
  · exact times.filter _
  · apply List.pairwise_filter.mpr
    apply order.imp
    intro a b h akey bkey
    simp only [decide_eq_true_eq] at akey bkey
    rcases h with h | ⟨_,h⟩
    · exact (lt_irrefl _ (akey ▸ bkey ▸ h)).elim
    · exact h
  · exact perm.filter _

def prior (zero : D) (prev : Option (Event K D)) (k : K) : D :=
  match prev with
  | none => zero
  | some e => if e.key = k then e.word else zero

/-- Executable address-grouped scan. A successful read can be cached exactly
like a write because its payload passed the equality check. -/
def scan (zero : D) (prev : Option (Event K D)) : List (Event K D) → Bool
  | [] => true
  | e :: es => accepts e (prior zero prev e.key) && scan zero (some e) es

theorem scan_replay (zero : D) (ys : List (Event K D)) (order : ys.Pairwise Before)
    (prev : Option (Event K D)) (s : K → D)
    (previous : ∀ p ∈ prev, ∀ e ∈ ys, p.key ≤ e.key)
    (same : ∀ e ∈ ys, s e.key = prior zero prev e.key) :
    scan zero prev ys = replay s ys := by
  induction ys generalizing prev s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    have lower (q : Event K D) (hq : q ∈ es) : e.key ≤ q.key := by
      rcases first q hq with h | ⟨h,_⟩
      · exact h.le
      · exact h.le
    simp only [scan,replay,←same e (.head es)]
    congr 1
    apply ih rest
    · intro p hp q hq
      simpa only [Option.mem_some_iff.mp hp] using lower q hq
    · intro q hq
      by_cases h : e.key = q.key
      · rw [←h,Function.update_self]
        simp [prior]
      · rw [Function.update_of_ne (Ne.symm h),same q (.tail e hq)]
        cases prev with
        | none => simp [prior,h]
        | some p =>
          have hp := previous p rfl e (.head es)
          have different : p.key ≠ q.key := fun eq => h (le_antisymm (lower q hq) (eq ▸ hp))
          simp [prior,h,different]

/-- The grouped checker accepts precisely the legal zero-initialized execution
in chronological order. Repeated addresses and reads preceding every write
are included. Neither sorted nor chronological acceptance is a premise. -/
theorem correct (zero : D) (xs ys : List (Event K D))
    (times : xs.Pairwise fun a b => a.time < b.time)
    (order : ys.Pairwise Before) (perm : xs.Perm ys) :
    scan zero none ys = true ↔ replay (fun _ => zero) xs = true := by
  rw [scan_replay zero ys order none (fun _ => zero) (by simp) (by simp [prior])]
  rw [replay_lanes,replay_lanes]
  exact forall_congr' fun k => by rw [grouped_lanes xs ys times order perm k]

end Paper7.WordSimulation.MemoryLog
#print axioms Paper7.WordSimulation.MemoryLog.correct
