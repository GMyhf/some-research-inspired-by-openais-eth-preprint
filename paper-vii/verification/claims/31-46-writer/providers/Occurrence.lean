import Lean

/-!
A finite event ledger for fixed, unconditionally evaluated receiver DAGs.
Outer lists are records and inner lists are phase-event lists.  An event
entry is a quotient exponent, not a declared cap.  Repeated-cap
recertification is intentionally needed only for the peak, not for estimating
the original record's actual accumulated depth.
-/
namespace CP131.PeakTrace

def maximum : List Nat → Nat
  | [] => 0
  | a :: l => max a (maximum l)

theorem le_maximum (a : Nat) (l : List Nat) (h : a ∈ l) : a ≤ maximum l := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left a (maximum l)
    · exact Nat.le_trans (ih h) (Nat.le_max_right b (maximum l))

theorem maximum_mem (l : List Nat) (h : 0 < maximum l) : maximum l ∈ l := by
  induction l with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons a l ih =>
    by_cases hle : maximum l ≤ a
    · rw [maximum, Nat.max_eq_left hle]
      exact List.mem_cons_self
    · have hl : a ≤ maximum l := by omega
      rw [maximum, Nat.max_eq_right hl] at h ⊢
      exact List.mem_cons_of_mem a (ih h)

def ledger (records : List (List (List Nat))) : List Nat :=
  records.flatten.flatten

def peak (records : List (List (List Nat))) : Nat := maximum (ledger records)

theorem event_le_peak (records : List (List (List Nat))) (r : List (List Nat))
    (hr : r ∈ records) (p : List Nat) (hp : p ∈ r) (b : Nat) (hb : b ∈ p) :
    b ≤ peak records :=
  le_maximum b _ (List.mem_flatten.mpr ⟨p, List.mem_flatten.mpr ⟨r, hr, hp⟩, hb⟩)

def recertify (records : List (List (List Nat))) (r : List (List Nat)) : List Nat :=
  r.map (fun _ => peak records)

theorem recertify_length (records : List (List (List Nat))) (r : List (List Nat)) :
    (recertify records r).length = r.length := List.length_map _

theorem recertify_member (records : List (List (List Nat))) (r : List (List Nat))
    (a : Nat) (ha : a ∈ recertify records r) : a = peak records := by
  obtain ⟨_, _, h⟩ := List.mem_map.mp ha
  exact h.symm

theorem actual_occurrence (records : List (List (List Nat)))
    (T : Nat) (Tpos : 0 < T)
    (lower : ∃ r ∈ records, ∃ a ∈ recertify records r, 2^T ≤ a+1) :
    ∃ r ∈ records, ∃ p ∈ r, ∃ b ∈ p, 2^T ≤ b+1 := by
  obtain ⟨r, _, a, ha, hl⟩ := lower
  rw [recertify_member records r a ha] at hl
  have two : 2 ≤ (2:Nat)^T := by
    cases T with
    | zero => omega
    | succ t => rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := t) (by decide); omega
  have pos : 0 < peak records := by omega
  have mem : peak records ∈ ledger records := maximum_mem _ pos
  obtain ⟨p, hp, hb⟩ := List.mem_flatten.mp mem
  obtain ⟨r', hr', hp'⟩ := List.mem_flatten.mp hp
  exact ⟨r', hr', p, hp', peak records, hb, hl⟩

/-- Bounds each actual event separately while retaining its phase. -/
inductive Valid : List (List Nat) → List Nat → Prop
  | nil : Valid [] []
  | cons {p : List Nat} {r : List (List Nat)} {a : Nat} {caps : List Nat} :
      (∀ b ∈ p, b ≤ a) → Valid r caps → Valid (p::r) (a::caps)

theorem recertify_valid (records : List (List (List Nat))) (r : List (List Nat))
    (hr : r ∈ records) : Valid r (recertify records r) := by
  have step : ∀ p ∈ r, ∀ b ∈ p, b ≤ peak records :=
    fun p hp b hb => event_le_peak records r hr p hp b hb
  clear hr
  induction r with
  | nil => exact .nil
  | cons p r ih =>
    exact .cons (step p (List.mem_cons_self)) (ih (fun p hp => step p (List.mem_cons_of_mem _ hp)))

/-- Generic composition: the application certificate includes the fit, rank
certificate, observed-word equality and the same public lift/precision law.
Certifying this on the tighter profile is a separate obligation. -/
theorem with_recertified_profile (records : List (List (List Nat))) (T : Nat)
    (Tpos : 0 < T) (Certified : (List (List Nat) → List Nat) → Prop)
    (cert : Certified (recertify records))
    (cap_lower : ∀ caps, Certified caps →
      (∀ r ∈ records, Valid r (caps r)) →
      ∃ r ∈ records, ∃ a ∈ caps r, 2^T ≤ a+1) :
    ∃ r ∈ records, ∃ p ∈ r, ∃ b ∈ p, 2^T ≤ b+1 :=
  actual_occurrence records T Tpos
    (cap_lower _ cert (fun r hr => recertify_valid records r hr))

end CP131.PeakTrace

#print axioms CP131.PeakTrace.actual_occurrence
#print axioms CP131.PeakTrace.event_le_peak
#print axioms CP131.PeakTrace.recertify_length
#print axioms CP131.PeakTrace.recertify_valid
#print axioms CP131.PeakTrace.with_recertified_profile
