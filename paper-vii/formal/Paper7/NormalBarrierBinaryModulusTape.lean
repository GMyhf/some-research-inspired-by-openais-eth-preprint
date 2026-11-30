import Paper7.NormalBarrierBinaryModulusArithmetic
import Paper7.QuadraticVerifierRankTapeSubstitution

/-! Serial coefficient tapes, low bit first. To shift modulo a monic
binary polynomial, read the previous top bit and then advance two tapes
together. A second pass writes every output bit from the preceding old
bit and the masked modulus bit. -/

namespace Paper7.NormalBarrier.BinaryModulus.RawTape
open QuadraticVerifier QuotientRecovery.BinaryBasis
open RankReduction.Tape (bit bit_add bit_mul)

def bits (r : Row k) := List.ofFn (fun i => bit (entry r i))

theorem bits_length (r : Row k) : (bits r).length=k := List.length_ofFn

def lastBit (a : Bool) : List Bool → Bool × ℕ
  | [] => (a,0)
  | b::bs => let r := lastBit b bs; (r.1,r.2+1)

theorem last_append (xs : List Bool) (a b : Bool) : lastBit a (xs++[b])=(b,xs.length+1) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,lastBit,ih,List.length_cons]

theorem last_correct (r : Row (d+1)) : lastBit false (bits r)=(bit (carry r),d+1) := by
  unfold bits
  rw [List.ofFn_succ',List.concat_eq_append,last_append,List.length_ofFn]
  rfl

def writePass (top : Bool) (previous : Bool) : List Bool → List Bool → List Bool × ℕ
  | r::rs,m::ms =>
    let v := writePass top r rs ms
    (Bool.xor previous (top && m)::v.1,v.2+5)
  | _,_ => ([],0)

theorem writePass_exact (top p : Bool) (r m : List Bool) (same : r.length=m.length) :
    (writePass top p r m).1=List.zipWith (fun prev b => Bool.xor prev (top && b)) (p::r) m ∧
    (writePass top p r m).2=5*r.length := by
  induction r generalizing m p with
  | nil => cases m <;> simp_all [writePass]
  | cons x xs ih =>
    cases m with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨data,cost⟩ := ih x ys (by simpa using same)
      simp only [writePass,List.zipWith_cons_cons,data,cost,List.length_cons,Nat.mul_succ,true_and]

def physicalPush (m r : List Bool) (a : Bool) : List Bool × ℕ :=
  let flow := lastBit false r
  let pass := writePass flow.1 a r m
  (pass.1,flow.2+pass.2)

theorem lag (r : Row (d+1)) (a : F) (i : Fin (d+1)) :
    (bit a::bits r)[i.val]'(by rw [List.length_cons,bits_length]; omega)=bit (entry (shift a r) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [shift,entry_packed]
  · simp only [Fin.val_succ,List.getElem_cons_succ,bits,List.getElem_ofFn,shift,entry_packed,Fin.cons_succ]
    rfl

theorem physicalPush_exact (m r : Row (d+1)) (a : F) :
    physicalPush (bits m) (bits r) (bit a)=(bits (push m r a),6*(d+1)) := by
  obtain ⟨record,cost⟩ := writePass_exact (bit (carry r)) (bit a) (bits r) (bits m) (by rw [bits_length,bits_length])
  dsimp only [physicalPush]
  rw [last_correct]
  apply Prod.ext
  · dsimp only
    rw [record]
    apply List.ext_getElem
    · simp [bits_length]
    · intro i h g
      have hi : i<d+1 := by simpa only [bits_length] using g
      have prev := lag r a (⟨i,hi⟩ : Fin (d+1))
      simp only [List.getElem_zipWith,bits,List.getElem_ofFn,push,entry_packed,bit_add,bit_mul]
      exact congrArg (fun b => Bool.xor b _) prev
  · dsimp only
    rw [cost,bits_length]
    omega

def addTape (a b : List Bool) : List Bool × ℕ :=
  let t := RankReduction.Tape.addBits a b
  (t.1,t.2+t.1.length)

theorem addTape_exact (a b : Row k) : addTape (bits a) (bits b)=(bits (addRow a b),4*k) := by
  obtain ⟨xs,cost⟩ := RankReduction.Tape.addBits_zip (bits a) (bits b) (by rw [bits_length,bits_length])
  have asBits : (RankReduction.Tape.addBits (bits a) (bits b)).1=bits (addRow a b) := by
    rw [xs]
    apply List.ext_getElem
    · simp [bits_length]
    · intro i _ _; simp [bits,entry_add,bit_add]
  exact Prod.ext asBits (by dsimp only [addTape]; rw [cost,asBits,bits_length,bits_length]; omega)

def physicalMul (m a : List Bool) : List Bool → List Bool × ℕ
  | [] => (List.replicate m.length false,m.length)
  | b::bs =>
    let t := physicalMul m a bs
    let shifted := physicalPush m t.1 false
    if b then
      let sum := addTape shifted.1 a
      (sum.1,t.2+1+shifted.2+sum.2)
    else (shifted.1,t.2+1+shifted.2)

theorem zero_bits (n : ℕ) : bits (zeroWord n)=List.replicate n false := by
  simp [bits,zeroWord,entry_packed,bit]

theorem physicalMul_exact (m a : Row (d+1)) (k : ℕ) (v : Fin k → F) :
    let x := physicalMul (bits m) (bits a) (List.ofFn (fun i => bit (v i)))
    x.1=bits (multiplyBits m a k v).1 ∧ x.2≤(d+1)+k*(10*(d+1)+1) := by
  induction k with
  | zero => simp [physicalMul,multiplyBits,bits_length,zero_bits]
  | succ k ih =>
    obtain ⟨vals,price⟩ := ih (v ∘ Fin.succ)
    let P := multiplyBits m a k (v ∘ Fin.succ)
    let T := physicalMul (bits m) (bits a) (List.ofFn (fun i => bit (v i.succ)))
    have hpush : physicalPush (bits m) T.1 false=(bits (push m P.1 0),6*(d+1)) := by
      change T.1=bits P.1 at vals
      rw [vals]
      exact physicalPush_exact m P.1 0
    have costs := addTape_exact (push m P.1 0) a
    have per := Nat.succ_mul k (10*(d+1)+1)
    dsimp only at price ⊢
    rw [List.ofFn_succ]
    change T.2≤(d+1)+k*(10*(d+1)+1) at price
    rcases field_zero_or_one (v 0) with z | one
    · simp only [physicalMul,z,show bit (0:F)=false from rfl,Bool.false_eq_true,if_false,multiplyBits,if_true,per]
      change (physicalPush (bits m) T.1 false).1=bits (push m P.1 0) ∧ T.2+1+(physicalPush (bits m) T.1 false).2≤_
      rw [hpush]
      exact ⟨rfl,by omega⟩
    · have nz : (1:F)≠0 := by decide
      simp only [physicalMul,one,show bit (1:F)=true from rfl,if_true,multiplyBits,nz,if_false,per]
      change (addTape (physicalPush (bits m) T.1 false).1 (bits a)).1=bits (addRow (push m P.1 0) a) ∧
        T.2+1+(physicalPush (bits m) T.1 false).2+(addTape (physicalPush (bits m) T.1 false).1 (bits a)).2≤_
      rw [hpush,costs]
      exact ⟨rfl,by omega⟩

end Paper7.NormalBarrier.BinaryModulus.RawTape

#print axioms Paper7.NormalBarrier.BinaryModulus.RawTape.physicalPush_exact
#print axioms Paper7.NormalBarrier.BinaryModulus.RawTape.physicalMul_exact
