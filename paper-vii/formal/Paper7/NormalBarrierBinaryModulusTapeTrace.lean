import Paper7.NormalBarrierBinaryModulusTape
import Paper7.NormalBarrierBinaryModulusTrace

/-! Tape evaluation for the trace probe. Each basis column writes a word,
multiplies, scans to its diagonal bit, and adds that bit to the parity. -/

namespace Paper7.NormalBarrier.BinaryModulus.RawTape
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis
open RankReduction.Tape (bit bit_add readAt)

def mulPrice (k : ℕ) := k+k*(10*k+1)

theorem product_exact (m a b : Row (d+1)) :
    (physicalMul (bits m) (bits a) (bits b)).1=bits (multiply m a b).1 ∧
    (physicalMul (bits m) (bits a) (bits b)).2≤mulPrice (d+1) :=
  physicalMul_exact m a (d+1) (entry b)

def physicalDiag (m a : List Bool) : List (Fin k) → Bool × ℕ
  | [] => (false,0)
  | i::is =>
    let basis := bits (packed (unit i))
    let product := physicalMul m a basis
    let dig := readAt product.1 i.val
    let t := physicalDiag m a is
    (Bool.xor dig.1 t.1,basis.length+product.2+dig.2+1+t.2)

theorem physicalDiag_exact (m a : Row (d+1)) (is : List (Fin (d+1))) :
    (physicalDiag (bits m) (bits a) is).1=bit (traceLoop m a is).1 ∧
    (physicalDiag (bits m) (bits a) is).2≤ is.length*(mulPrice (d+1)+2*(d+1)+1) := by
  induction is with
  | nil => exact ⟨rfl,by simp [physicalDiag]⟩
  | cons i is ih =>
    let b := packed (unit i)
    let v := multiply m a b
    let val := physicalMul (bits m) (bits a) (bits b)
    obtain ⟨prod,price⟩ := product_exact m a b
    have hh : i.val < (bits v.1).length := by rw [bits_length]; exact i.isLt
    have read : readAt val.1 i.val=(bit (entry v.1 i),i.val+1) := by
      change val.1=bits v.1 at prod
      rw [prod,RankReduction.Tape.readAt_exact _ _ hh]
      simp only [bits,List.getElem_ofFn]
    change Bool.xor (readAt val.1 i.val).1 _=bit (entry v.1 i+(traceLoop m a is).1) ∧
      (bits b).length+val.2+(readAt val.1 i.val).2+1+(physicalDiag (bits m) (bits a) is).2≤_
    rw [read,ih.1,bit_add,bits_length,List.length_cons,Nat.succ_mul]
    change val.2≤mulPrice (d+1) at price
    exact ⟨rfl,by have := i.isLt; have := ih.2; omega⟩

def physicalPower (m b : List Bool) (d : ℕ) : ℕ → List Bool × ℕ
  | 0 => let one := bits (oneWord d); (one,one.length)
  | j+1 =>
    let last := physicalPower m b d j
    let v := physicalMul m last.1 b
    (v.1,last.2+v.2)

theorem physicalPower_exact (m b : Row (d+1)) (j : ℕ) :
    (physicalPower (bits m) (bits b) d j).1=bits (power m b j).1 ∧
    (physicalPower (bits m) (bits b) d j).2≤d+1+j*mulPrice (d+1) := by
  induction j with
  | zero => exact ⟨rfl,by simp [physicalPower,bits_length]⟩
  | succ j ih =>
    obtain ⟨prod,price⟩ := product_exact m (power m b j).1 b
    simp only [physicalPower,ih.1,power,prod,Nat.succ_mul,true_and]
    omega

def physicalBit (m b a : List Bool) (d j : ℕ) : Bool × ℕ :=
  let p := physicalPower m b d j
  let v := physicalMul m a p.1
  let t := physicalDiag m v.1 (List.finRange (d+1))
  (t.1,p.2+v.2+t.2)

def probePrice (k j : ℕ) := k+(j+1)*mulPrice k+k*(mulPrice k+2*k+1)

theorem physicalBit_exact (m b a : Row (d+1)) (j : ℕ) :
    (physicalBit (bits m) (bits b) (bits a) d j).1=bit (traceBit m b a j).1 ∧
    (physicalBit (bits m) (bits b) (bits a) d j).2≤probePrice (d+1) j := by
  obtain ⟨p,pcost⟩ := physicalPower_exact m b j
  obtain ⟨v,vcost⟩ := product_exact m a (power m b j).1
  obtain ⟨t,tcost⟩ := physicalDiag_exact m (multiply m a (power m b j).1).1 (List.finRange (d+1))
  simp only [List.length_finRange] at tcost
  simp only [physicalBit,p,v,t,probePrice,traceBit,traceWord,true_and]
  rw [Nat.succ_mul j]
  omega

end Paper7.NormalBarrier.BinaryModulus.RawTape

#print axioms Paper7.NormalBarrier.BinaryModulus.RawTape.physicalBit_exact
