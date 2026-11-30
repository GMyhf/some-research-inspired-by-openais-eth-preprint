import CanonicalScanPrints
import Paper7.NativeDfsFileOperations

namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.NativeDfsControl.Files

def halfScan : Scan :=
  ⟨.tag, fun q b => match q,b with
    | .tag,true => (.payload,none)
    | .payload,true => (.tag,some true)
    | _,_ => (.done,none)⟩

def parityScan : Scan :=
  ⟨.tag, fun q b => match q,b with
    | .tag,true => (.payload,none)
    | .payload,true => (.tag,none)
    | .tag,false => (.done,some false)
    | .payload,false => (.done,some true)
    | _,_ => (.done,none)⟩

theorem half_sem (c : Nat) : halfScan.result .tag (unary c) = tally (c/2) := by
  match c with
  | 0 => rfl
  | 1 => rfl
  | c+2 =>
    have h : halfScan.result .tag (unary (c+2)) = true::halfScan.result .tag (unary c) := rfl
    rw [h,half_sem c,show (c+2)/2=c/2+1 by omega]
    rfl

theorem parity_sem (c : Nat) :
    parityScan.result .tag (unary c) = [decide (c%2=1)] := by
  match c with
  | 0 => rfl
  | 1 => rfl
  | c+2 =>
    have h : parityScan.result .tag (unary (c+2)) = parityScan.result .tag (unary c) := rfl
    rw [h,parity_sem c,show (c+2)%2=c%2 by omega]

theorem prints_signed : Prints unary signed :=
  ((halfScan.prints.reindex unary).congr half_sem).both
    ((parityScan.prints.reindex unary).congr parity_sem)

#print axioms prints_signed
end SharpUpper.Canonical.Physical.CPCursor
