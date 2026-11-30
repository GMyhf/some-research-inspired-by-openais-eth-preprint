import PhysicalGreedyCompare
import Paper7.NativeDfsNumberedField
import Paper7.NativeDfsFileTerms
import Paper7.CircuitBlocksDeployedReversal

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 ETHSharpOuter.PhysicalGreedy
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

def powerTerm : ℕ→Term 1
  | 0 => .constant 1
  | d+1 => (powerTerm d).times (.var 0)

theorem powerTerm_eq (d M : ℕ) :
    (powerTerm d).eval (fun _ : Fin 1=>M)=M^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [powerTerm,Term.times_value,ih,pow_succ];rfl

theorem actual_power (d : ℕ) :
    Prints (fun M : ℕ=>tally M) (fun M=>tally (M^d)) := by
  exact (term _ (by decide:1≤252) (fun M _=>M) (fun _=>copy _) (powerTerm d)).congr
    (fun M=>congrArg tally (powerTerm_eq d M))

structure Threshold (d : ℕ) where
  M : ℕ
  width : ℕ
  found : ℕ
  fits_found : found < 2^width
  fits_power : M^d < 2^width

def Threshold.input {d : ℕ} (s : Threshold d) : Word := pair (tally s.M) (mask s.width s.found)

/-- For each fixed clause-width gap, the physical program raises the measured
M to that power and performs the actual compact >= test. The threshold is
not given for free and no clause menu is used. -/
theorem actual_threshold (d : ℕ) :
    Prints (Threshold.input (d:=d)) (fun s => [decide (s.M^d ≤ s.found)]) := by
  let src := Threshold.input (d:=d)
  have M : Prints src (fun s : Threshold d=>tally s.M) := fst_ _ _
  have old : Prints src (fun s : Threshold d=>mask s.width s.found) := snd_ _ _
  have wid : Prints src (fun s : Threshold d=>tally s.width) :=
    old.length_.congr (fun s=>congrArg tally (size s.width s.found))
  have pow_ : Prints src (fun s : Threshold d=>tally (s.M^d)) :=
    M.then_ ((actual_power d).reindex Threshold.M)
  have val : Prints src (fun s : Threshold d=>mask s.width (s.M^d)) := by
    have a := binaryId src Threshold.width (fun s=>s.M^d) wid pow_ (fun s=>s.fits_power)
    have reversed := a.then_ (Paper7.CircuitBlocks.Boundary.Deployment.reverse_file.reindex
      (fun s : Threshold d=>Paper7.CircuitEncoding.Code.field s.width (s.M^d)))
    apply reversed.congr
    intro s
    have shape : Paper7.CircuitEncoding.Code.field s.width (s.M^d)=(mask s.width (s.M^d)).reverse := by
      unfold Paper7.CircuitEncoding.Code.field mask
      rw [Paper7.NativeBinary.low_digits,Paper7.NativePublicBinary.reverse_ofFn]
      apply congrArg List.ofFn
      funext j
      have e : j.rev.val=s.width-1-j.val := by
        change s.width-(j.val+1)=_; omega
      rw [e]
      exact Paper7.UniversalGenerator.digits_bit _ _ s.fits_power j
    change (Paper7.CircuitEncoding.Code.field s.width (s.M^d)).reverse=_
    rw [shape,List.reverse_reverse]
  let args (s : Threshold d) : CompareInput := ⟨s.width,s.found,s.M^d,s.fits_found,s.fits_power⟩
  have flag := (old.both val).then_ (binary_less.reindex args)
  exact (flag.then_ (substitute _ (fun b=>[!b]))).congr (fun s=>by
    change [!decide (s.found<s.M^d)]=[decide (s.M^d≤s.found)]
    by_cases h:s.M^d≤s.found
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h])

#print axioms actual_threshold
end ETHSharpOuter.SparseDfs.Flower



