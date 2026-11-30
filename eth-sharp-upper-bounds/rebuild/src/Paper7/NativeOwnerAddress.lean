import Paper7.NativeOwnedExponent
import Paper7.FinitePrecisionModeLabels

/-! The original two printed symbols determine the owner field by
the retained tile digit. This computes its address from public tile
coordinates, without receiving a preselected ownership bit. -/
namespace Paper7.NativeOwnerAddress
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter NativePackets NativeTiles FiniteTiles ModeLabels

def positive (x:Term k):Term k:=x.minus (x.minus (.constant 1))
def bitT (half tile:Term k):Term k:=positive ((tile.plus (.constant 1)).minus half)
def ownerAt (width symbols half tile:Term k):Term k:=symbols.plus (width.times (bitT half tile))

theorem positive_value (x:Term k) (v:Fin k→ℕ):
    (positive x).eval v=if x.eval v=0 then 0 else 1:=by
  simp only [positive,Term.minus,Term.eval,Bin.eval]
  split <;> omega

theorem bit_value (half tile:Term k) (v:Fin k→ℕ):
    (bitT half tile).eval v=if half.eval v≤tile.eval v then 1 else 0:=by
  rw [bitT,positive_value]
  simp only [Term.minus,Term.plus,Term.eval,Bin.eval]
  split_ifs <;> omega

theorem original (width symbols half tile:Term k) (v:Fin k→ℕ) (d:ℕ)
    (power:half.eval v=2^d) (small:tile.eval v<2^(d+1)):
    (ownerAt width symbols half tile).eval v=
      symbols.eval v+width.eval v*(if digit d (tile.eval v) then 1 else 0):=by
  simp only [ownerAt,Term.plus,Term.times_value,Term.eval,Bin.eval,bit_value]
  simp only [digit,Nat.mod_eq_of_lt small,decide_eq_true_eq,power]

theorem within (width symbols half tile:Term k) (v:Fin k→ℕ):
    (ownerAt width symbols half tile).eval v+width.eval v≤symbols.eval v+2*width.eval v:=by
  simp only [ownerAt,Term.plus,Term.times_value,Term.eval,Bin.eval,bit_value]
  split_ifs <;> omega

#print axioms original
end Paper7.NativeOwnerAddress
