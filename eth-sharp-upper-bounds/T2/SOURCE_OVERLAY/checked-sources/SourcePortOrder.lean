import PortCode
import Mathlib.Data.List.FinRange

/-!
# Shared physical order for the two ends of an incidence block

The global ordering is the order on `Fin E` of the declared source edge
identifiers. A vertex consumes its increasing incident-edge subsequence.
Its local descriptor contains the matching increasing edge-ID list;
filtering the pair (edge ID,received bit) by the other endpoint retains
the very same numerical bit order on either end, even when a block is
noncontiguous. No compatibility with an arbitrary ordering is presumed.

CP74 compatibility: `Paper7.NativeDfsNetwork.PortWords.word` uses
`NativePhysicalSlots.slots f = List.finRange E |>.filter f`, the same
definition. Its `transport` theorem exposes any increasing onto local
enumeration. This file has no external file-call or machine claim.
-/
namespace SharpETH.Compact
variable {E : ℕ} {G H : Type} [DecidableEq G] [DecidableEq H]

def portIds {D : Type} [DecidableEq D] (endpoint : Fin E → D) (v : D) :
    List (Fin E) := (List.finRange E).filter (fun e => decide (endpoint e = v))

/-- This matches the actual source-order definition of CP74 PortWords.word. -/
def sourceBits {D : Type} [DecidableEq D] (endpoint : Fin E → D) (v : D)
    (σ : Fin E → Bool) : List Bool := (portIds endpoint v).map σ

def pairIds (left : Fin E → G) (right : Fin E → H) (g : G) (h : H) :
    List (Fin E) := (List.finRange E).filter
      (fun e => decide (left e = g) && decide (right e = h))

def pairBits (left : Fin E → G) (right : Fin E → H) (g : G) (h : H)
    (σ : Fin E → Bool) : List Bool := (pairIds left right g h).map σ

/-- No truncating zip on malformed input. -/
def restrictPorts {D : Type} [DecidableEq D] (ids : List (Fin E))
    (other : Fin E → D) (v : D) (raw : List Bool) : Option (List Bool) :=
  if ids.length = raw.length then
    some (((ids.zip raw).filter (fun z => decide (other z.1 = v))).map Prod.snd)
  else none

private theorem zip_self_map {α β : Type} (xs : List α) (f : α → β) :
    xs.zip (xs.map f) = xs.map (fun x => (x,f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x,f x) :: xs.zip (xs.map f) = (x,f x) :: xs.map (fun z => (z,f z))
    rw [ih]

private theorem paired_filter {α β : Type} (xs : List α) (f : α → β) (p : α → Bool) :
    ((xs.map (fun x => (x,f x))).filter (fun z => p z.1)).map Prod.snd =
      (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h,ih]

theorem restrict_source_left (left : Fin E → G) (right : Fin E → H) (g : G) (h : H)
    (σ : Fin E → Bool) :
    restrictPorts (portIds left g) right h (sourceBits left g σ) =
      some (pairBits left right g h σ) := by
  unfold restrictPorts sourceBits
  rw [List.length_map, if_pos rfl, zip_self_map, paired_filter (portIds left g) σ (fun e => decide (right e = h))]
  simp only [portIds, pairBits, pairIds, List.filter_filter, Bool.and_comm]

theorem restrict_source_right (left : Fin E → G) (right : Fin E → H) (g : G) (h : H)
    (σ : Fin E → Bool) :
    restrictPorts (portIds right h) left g (sourceBits right h σ) =
      some (pairBits left right g h σ) := by
  unfold restrictPorts sourceBits
  rw [List.length_map, if_pos rfl, zip_self_map, paired_filter (portIds right h) σ (fun e => decide (left e = g))]
  simp only [portIds, pairBits, pairIds, List.filter_filter]

/-- Decode one block from a full local D1 word using the edge-label bank. -/
def decodePair {D : Type} [DecidableEq D] (N d : ℕ)
    (ids : List (Fin E)) (other : Fin E → D) (v : D) (raw : List Bool) :
    Option (ChoiceWord N d) :=
  (restrictPorts ids other v raw).bind (ChoiceWord.decodePorts N d)

theorem decode_pair_agrees (N d : ℕ)
    (left : Fin E → G) (right : Fin E → H) (g : G) (h : H)
    (σ : Fin E → Bool) :
    decodePair N d (portIds left g) right h (sourceBits left g σ) =
      decodePair N d (portIds right h) left g (sourceBits right h σ) := by
  unfold decodePair
  rw [restrict_source_left,restrict_source_right]

theorem invalid_pair_code (N d : ℕ)
    (left : Fin E → G) (right : Fin E → H) (g : G) (h : H)
    (σ : Fin E → Bool)
    (layout : (pairIds left right g h).length = Nat.clog 2 (N.choose d)) :
    decodePair N d (portIds left g) right h (sourceBits left g σ) = none ↔
      N.choose d ≤ lowNum (pairBits left right g h σ) := by
  unfold decodePair
  rw [restrict_source_left]
  simp [ChoiceWord.rejected_ports_iff, pairBits, layout]

def valueOrZero {R : Type} [Zero R] {N d : ℕ}
    (code : Option (ChoiceWord N d)) (f : ChoiceWord N d → R) : R :=
  match code with | none => 0 | some a => f a

theorem reject_means_zero {R : Type} [Zero R] (N d : ℕ)
    (left : Fin E → G) (right : Fin E → H) (g : G) (h : H)
    (σ : Fin E → Bool)
    (layout : (pairIds left right g h).length = Nat.clog 2 (N.choose d))
    (invalid : N.choose d ≤ lowNum (pairBits left right g h σ))
    (f : ChoiceWord N d → R) :
    valueOrZero (decodePair N d (portIds left g) right h (sourceBits left g σ)) f = 0 ∧
    valueOrZero (decodePair N d (portIds right h) left g (sourceBits right h σ)) f = 0 := by
  have hleft := (invalid_pair_code N d left right g h σ layout).2 invalid
  rw [← decode_pair_agrees N d left right g h σ, hleft]
  exact ⟨rfl,rfl⟩

#print axioms restrict_source_left
#print axioms restrict_source_right
#print axioms decode_pair_agrees
#print axioms invalid_pair_code
#print axioms reject_means_zero
end SharpETH.Compact


