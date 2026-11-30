import CanonicalLiteralPrints
import Paper7.NativeDfsPolynomialFiles
import Paper7.NativeDfsComparedFields

namespace SharpUpper.Canonical
open Paper7.NativeDfsControl.Files
open Physical.CPCursor

def appears (rows : Rows) (v : Nat) : Bool :=
  rows.any (fun row => row.any fun c => c / 2 == v)

def usedMask (n : Nat) (rows : Rows) : Word :=
  (List.range n).map (appears rows)

def unused (n : Nat) (rows : Rows) : Nat :=
  ((usedMask n rows).filter (! ·)).length

theorem usedMask_length (n : Nat) (rows : Rows) :
    (usedMask n rows).length = n := by simp [usedMask]

theorem usedMask_at {n : Nat} (rows : Rows) (i : Fin n) :
    (usedMask n rows)[i.val]'(by rw [usedMask_length]; exact i.isLt) = appears rows i.val := by
  simp [usedMask]

theorem appears_iff (rows : Rows) (v : Nat) :
    appears rows v = true ↔ ∃ row ∈ rows, ∃ c ∈ row, c/2=v := by
  simp [appears]

theorem ticks_unused (w : Word) :
    w.flatMap (fun b => if b then [] else [true]) = tally (w.filter (! ·)).length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [ih,tally,List.replicate_succ]

/-- Physical reduction from a declared-ID occurrence bitmap to one tally per
absent variable. Building the bitmap from source is a separate obligation. -/
theorem computes_unused_of_mask (mask : Computes
    (fun a : Nat × Rows => source a.1 a.2)
    (fun a => usedMask a.1 a.2)) :
    Computes (fun a : Nat × Rows => source a.1 a.2)
      (fun a => tally (unused a.1 a.2)) :=
  (mask.then_ (substitute _ (fun b => if b then [] else [true])).computes).congr
    (fun a => ticks_unused (usedMask a.1 a.2))

/-- Exact real unary comparison: c/2 and v compare by both directed differences.
Polarity is ignored. Repeated witnesses do not change the occurrence predicate. -/
theorem prints_same_id :
    Prints (fun a : Nat × Nat => pair (unary a.1) (tally a.2))
      (fun a => [decide (a.1/2=a.2)]) := by
  let src := fun a : Nat × Nat => pair (unary a.1) (tally a.2)
  have q : Prints src (fun a => tally (a.1/2)) :=
    (fst_ (fun a : Nat × Nat => unary a.1) (fun a => tally a.2)).then_
      ((halfScan.prints.reindex (fun a : Nat × Nat => unary a.1)).congr (fun a => half_sem a.1))
  have v := snd_ (fun a : Nat × Nat => unary a.1) (fun a => tally a.2)
  have lt := (q.both v).then_ (difference (fun a : Nat × Nat => tally (a.1/2)) (fun a => tally a.2))
  have gt := (v.both q).then_ (difference (fun a : Nat × Nat => tally a.2) (fun a => tally (a.1/2)))
  apply ((lt.append gt).ifEmpty (constant src [true]) (constant src [false])).congr
  intro a
  simp only [tally,Paper7.NativeDfsControl.Files.tally,List.length_append,List.length_replicate]
  by_cases h : a.1/2=a.2
  · simp [h]
  · have hz : a.1/2-a.2+(a.2-a.1/2) ≠ 0 := by omega
    simp only [if_neg hz,decide_eq_false h]

#print axioms computes_unused_of_mask
#print axioms prints_same_id
end SharpUpper.Canonical
