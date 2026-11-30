import PhysicalGreedyRanked
import Paper7.NativeBinaryWords

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl.Files NativeBinary FinitePrecision
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy

theorem exclusive_power_mask (w : Nat) :
    mask (w+1) (2^w) = List.replicate w false ++ [true] := by
  rw [mask,low_digits,List.ofFn_succ_last]
  have low : (fun j : Fin w=>(2^w).testBit j.castSucc.val)=(fun _=>false) := by
    funext j
    exact Nat.testBit_two_pow_of_ne (by
      change w≠j.val
      exact Nat.ne_of_gt j.isLt)
  rw [low]
  simp

def tannerInput (a : Nat × Word) := pair (tally a.1) a.2

def rankSeed (a : Nat × Word) : Bank :=
  ⟨mask (a.1+1) 0,mask (a.1+1) 0,mask 2 2,pair (mask (a.1+1) (2^a.1)) a.2⟩

/-- Actual uniform search launch from a measured candidate width and body.
The exponentially large exclusive limit appears only as a one-hot binary
word of width w+1, never as a unary counter or prepared table. -/
theorem actual_rank_seed : Prints tannerInput (fun a=>(rankSeed a).encode) := by
  have original := copy tannerInput
  have p : Prints tannerInput (fun a=>List.replicate a.1 false) := by
    apply (original.first.then_ (substitute (fun a : Nat × Word=>tally a.1)
      (fun _=>[false]))).congr
    intro a
    rw [←List.map_eq_flatMap,List.map_const',tally,List.length_replicate]
  have limit : Prints tannerInput (fun a=>mask (a.1+1) (2^a.1)) := by
    apply (p.append (constant _ [true])).congr
    intro a
    exact (exclusive_power_mask a.1).symm
  have zero : Prints tannerInput (fun a=>mask (a.1+1) 0) := by
    apply (p.tag false).congr
    intro a
    simp [mask,low_digits]
  have keep : Prints tannerInput (fun a=>mask 2 2) := constant _ _
  exact zero.both (zero.both (keep.both (limit.both original.second)))

theorem rank_seed_identity (w : Nat) (body : Word) (score : Nat→Nat) :
    (rankSeed (w,body)).encode = (render (w+1) 2 (2^w) body score 2 0).encode := rfl

#print axioms exclusive_power_mask
#print axioms actual_rank_seed
#print axioms rank_seed_identity
end SharpETH.GeneralSender.ClauseBank

