import CanonicalScanPrints
import Paper7.NativeDfsFileOperations

namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.NativeDfsControl.Files

def escapedHead : Scan :=
  ⟨.tag, fun q b => match q with
    | .tag => (if b then .payload else .done, none)
    | .payload => (.tag, some b)
    | _ => (.done,none)⟩

def escapedTail : Scan :=
  ⟨.tag, fun q b => match q with
    | .tag => (if b then .payload else .reject, none)
    | .payload => (.tag, none)
    | .reject => (.reject, some b)
    | _ => (.done,none)⟩

theorem head_exact (w s : Word) : escapedHead.result .tag (frame w ++ s) = w := by
  induction w with
  | nil => cases s <;> rfl
  | cons b w ih =>
    have e : escapedHead.result .tag (frame (b::w) ++ s) =
        b :: escapedHead.result .tag (frame w ++ s) := rfl
    rw [e,ih]

theorem tail_copy (s : Word) : escapedTail.result .reject s = s := by
  induction s with
  | nil => simp [Scan.result]
  | cons b s ih =>
    have h : escapedTail.result .reject (b::s) = b::escapedTail.result .reject s := rfl
    rw [h,ih]

theorem tail_exact (w s : Word) : escapedTail.result .tag (frame w ++ s) = s := by
  induction w with
  | nil =>
    have e : escapedTail.result .tag (frame [] ++ s) = escapedTail.result .reject s := rfl
    rw [e,tail_copy]
  | cons b w ih =>
    have e : escapedTail.result .tag (frame (b::w) ++ s) =
        escapedTail.result .tag (frame w ++ s) := rfl
    rw [e,ih]

/-- Decode exactly one escaped item and preserve the remaining source bits,
using normalized bounded physical computations. -/
theorem prints_unframe {α : Type} (w s : α → Word) :
    Prints (fun x => frame (w x) ++ s x) (fun x => Paper7.NativeDfsControl.Files.pair (w x) (s x)) :=
  ((escapedHead.prints.reindex (fun x => frame (w x) ++ s x)).congr (fun x => head_exact (w x) (s x))).both
    ((escapedTail.prints.reindex (fun x => frame (w x) ++ s x)).congr (fun x => tail_exact (w x) (s x)))

theorem prints_uncons {α β : Type} (enc : α → Word) (a : β → α) (as : β → List α) :
    Prints (fun x => encodeList enc (a x :: as x))
      (fun x => Paper7.NativeDfsControl.Files.pair (enc (a x)) (encodeList enc (as x))) :=
  (dropOne (fun _ : β => true) (fun x => frame (enc (a x)) ++ encodeList enc (as x))).then_
    (prints_unframe (enc ∘ a) (fun x => encodeList enc (as x)))

#print axioms prints_unframe
#print axioms prints_uncons
end SharpUpper.Canonical.Physical.CPCursor
