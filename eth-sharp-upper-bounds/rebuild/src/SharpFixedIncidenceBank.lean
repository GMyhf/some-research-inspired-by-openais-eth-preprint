import SharpFixedHalfPacking

namespace SharpETH.Fixed.Incidence

variable {L E : ℕ}

/-- Each item is an old wire occurrence and its true left vertex, in the
deterministic traversal of parsed clause rows and equality rows. -/
abbrev Occurrence (L E : ℕ) := Fin L × Fin E

def packed (seen : List (Fin E)) : List (Occurrence L E) → List (Fin L × (Fin E × Bool))
  | [] => []
  | (v,w)::rest => (v,(w,decide (w ∈ seen))) :: packed (w::seen) rest

theorem keep_owners (seen : List (Fin E)) (xs : List (Occurrence L E)) :
    (packed seen xs).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing seen with
  | nil => rfl
  | cons q xs ih => cases q; simp [packed,ih]

theorem keep_tags (seen : List (Fin E)) (xs : List (Occurrence L E)) :
    (packed seen xs).map Prod.snd = tagOccurrences seen (xs.map Prod.snd) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons q xs ih => cases q; simp [packed,tagOccurrences,ih]

theorem bank_length (xs : List (Occurrence L E)) :
    (packed [] xs).length=xs.length := by
  have h:=congrArg List.length (keep_owners [] xs)
  simpa using h

def left (xs : List (Occurrence L E)) (i : Fin (packed [] xs).length) :=
  ((packed [] xs)[i.val]).1

def right (xs : List (Occurrence L E)) (i : Fin (packed [] xs).length) :=
  ((packed [] xs)[i.val]).2.1

def half (xs : List (Occurrence L E)) (i : Fin (packed [] xs).length) :=
  ((packed [] xs)[i.val]).2.2

theorem one_each (xs : List (Occurrence L E)) (w : Fin E) (b : Bool)
    (two : (xs.map Prod.snd).count w = 2) :
    ((packed [] xs).map Prod.snd).count (w,b)=1 := by
  rw [keep_tags]
  exact two_occurrences_exact_halves _ _ two b

/-- A native callback takes the actual word from the increasing physical
edge scan; arbitrary other row orders are not used by the compiled bank. -/
def localWord (endp : Fin N → Fin V) (v : Fin V) (γ : Fin N → Bool) : List Bool :=
  (((List.finRange N).filter (fun i=>decide (endp i = v))).map γ)

def localKey (B : ℕ) (id bits : List Bool) : List Bool :=
  id ++ bits ++ List.replicate (B - bits.length) false

theorem local_word_eq (endp : Fin N → Fin V) (v : Fin V) (γ δ : Fin N → Bool)
    (h : ∀ i, endp i=v → γ i=δ i) : localWord endp v γ = localWord endp v δ := by
  unfold localWord
  apply List.map_congr_left
  intro i hi
  exact h i (of_decide_eq_true (List.mem_filter.mp hi).2)

theorem local_key_eq (B : ℕ) (id : List Bool)
    (endp : Fin N → Fin V) (v : Fin V) (γ δ : Fin N → Bool)
    (h : ∀ i, endp i=v → γ i=δ i) :
    localKey B id (localWord endp v γ) = localKey B id (localWord endp v δ) := by
  rw [local_word_eq endp v γ δ h]

#print axioms keep_owners
#print axioms keep_tags
#print axioms bank_length
#print axioms one_each
#print axioms local_word_eq
#print axioms local_key_eq
end SharpETH.Fixed.Incidence
