import NativeLocalBranches
import Paper7.NativeBinaryMask

/-! Assemble computed low bits and measured zero padding as one complete
physical word. Width two is an actual precondition, not a free padding
assumption. -/
noncomputable section
namespace Paper7.DiagonalCompose.LocalBranches
open NativeDfsControl.Files WordClass.Physical

variable {A : Type} {src : A→List Bool}

theorem two_low_bits (p : A→Nat) (lo hi : A→Bool)
    (width : Num src p) (wide : ∀i,2≤p i) (low : Flag src lo) (high : Flag src hi) :
    Prints src (fun i=>BitStream.low (p i) ((lo i).toNat+2*(hi i).toNat) []) := by
  let k := fun i=>p i-2
  have exactWidth : ∀i,p i=k i+1+1 := by intro i;have h:=wide i;dsimp [k];omega
  have w : Prints src (fun i=>tally ((k i+1)+1)) :=
    width.congr (fun i=>congrArg tally (exactWidth i))
  have one := w.then_ (predecessor (fun i=>k i+1))
  have two := one.then_ (predecessor k)
  have zero : Prints src (fun i=>List.replicate (k i) false) := by
    apply (two.then_ (substitute _ (fun _=>[false]))).congr
    intro i
    rw [←List.map_eq_flatMap,List.map_const']; simp [tally]
  apply (low.append (high.append zero)).congr
  intro i
  rw [exactWidth i]
  cases l : lo i <;> cases h : hi i <;>
    simp [BitStream.low,NativeBinary.low_zero]

#print axioms two_low_bits
end Paper7.DiagonalCompose.LocalBranches
