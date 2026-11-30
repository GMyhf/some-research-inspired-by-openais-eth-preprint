import CanonicalScanPrints
import Paper7.NativeDfsFileOperations
namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.NativeDfsControl.Files

def countScan : Scan :=
  ⟨.tag, fun q b => match q,b with
    | .tag,true => (.payload,some true)
    | .tag,false => (.done,none)
    | .payload,true => (.reject,none)
    | .payload,false => (.tag,none)
    | .reject,_ => (.payload,none)
    | _,_ => (.done,none)⟩

theorem count_skip (w s : Word) :
    countScan.result .payload (frame w ++ s) = countScan.result .tag s := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have e : countScan.result .payload (frame (b::w) ++ s) =
      countScan.result .payload (frame w ++ s) := rfl
    rw [e,ih]

theorem count_list {α : Type} (enc : α → Word) (l : List α) :
    countScan.result .tag (encodeList enc l) = tally l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change true :: countScan.result .payload (frame (enc a) ++ encodeList enc l) = _
    rw [count_skip,ih]
    rfl

theorem prints_list_count {α : Type} (enc : α → Word) :
    Prints (encodeList enc) (fun l=>tally l.length) :=
  (countScan.prints.reindex (encodeList enc)).congr (count_list enc)

#print axioms prints_list_count
end SharpUpper.Canonical.Physical.CPCursor
