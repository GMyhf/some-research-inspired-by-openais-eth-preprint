import Paper7.NativeBooleanBinaryMedia
import Paper7.NativeBooleanInputHeader
import Paper7.NativeBooleanQueryGuard
import Paper7.NativeBooleanZeroPadding

/-! On the real original file, the deterministic candidate header has
exactly one input count. The unused standard witness suffix is all zero. -/
namespace Paper7.NativeBoolean.BinaryQuery
open ReductionLanguages CircuitLanguages CircuitLanguages.Preparation NativeBinary
open WordSimulation.MultiTape ScatteredInput BinaryCode

theorem original_symbol (D : Description) (y : Fin (7*D.write.length+1)→Bool)
    (i : ℕ) (hi : i<D.write.length) :
    rawPair (query D) y (7*D.write.length+1+7*i+1:ℕ)=digits (Streaming.sym .blank D.write i) 1:=by
  have h:=package_read D.write y (1:Fin 7) (i:ℤ)
  rw [Field.read,if_pos (by constructor;omega;change (i:ℤ)<(D.write.length:ℤ);omega)] at h
  simpa only [Field.index,Int.toNat_natCast] using h

theorem original_witness (D : Description) (y : Fin (7*D.write.length+1)→Bool)
    (i : Fin (7*D.write.length+1)) : rawPair (query D) y (14*D.write.length+1+i.val:ℕ)=y i:=by
  have addr:14*D.write.length+1+i.val=(query D).1+1+(query D).1+i.val:=by
    change 14*D.write.length+1+i.val=D.write.length*7+1+D.write.length*7+i.val
    omega
  rw [addr,pair_choice]

theorem pair_header (D : Description) (y : Fin (7*D.write.length+1)→Bool) :
    ResidueHeaders.Header (rawPair (query D) y) 0 (7*D.write.length):=by
  rw [ResidueHeaders.spec]
  have len : (query D).1=7*D.write.length:=by change D.write.length*7=7*D.write.length;omega
  simp only [Nat.zero_add]
  constructor
  · intro i hi;exact pair_prefix _ _ i (by rw [len];exact hi)
  · simpa only [len] using pair_boundary (query D) y

theorem original_guard (D : Description) (y : Fin (7*D.write.length+1)→Bool)
    (n : ℕ) (small : n<D.write.length) :
    Guards (rawPair (query D) y) D.write.length n ↔ n=D.inputs ∧ tailZero D.inputs y:=by
  constructor
  · rintro ⟨_,before,at_,pad⟩
    have eq : n=D.inputs:=by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lo|hi
      · rw [original_symbol D y n small,first_divider D n lo] at at_
        contradiction
      · have bad:=before ⟨D.inputs,hi⟩
        rw [original_symbol D y D.inputs (input_small D),at_divider] at bad
        contradiction
    refine ⟨eq,?_⟩
    subst n
    intro i hi
    let j:Fin (7*D.write.length+1-D.inputs):=⟨i.val-D.inputs,by have:=i.isLt;omega⟩
    have z:=pad j
    have address : 14*D.write.length+1+D.inputs+j.val=14*D.write.length+1+i.val:=by dsimp [j];omega
    rw [address,original_witness] at z
    exact z
  · rintro ⟨rfl,pad⟩
    refine ⟨pair_header D y,?_,?_,?_⟩
    · intro i
      rw [original_symbol D y i.val (lt_trans i.isLt (input_small D)),first_divider D i.val i.isLt]
    · rw [original_symbol D y D.inputs (input_small D),at_divider]
    · intro i
      let j:Fin (7*D.write.length+1):=⟨D.inputs+i.val,by have:=i.isLt;have:=input_small D;omega⟩
      have address : 14*D.write.length+1+D.inputs+i.val=14*D.write.length+1+j.val:=by dsimp [j];omega
      rw [address,original_witness]
      exact pad j (by dsimp [j];omega)

#print axioms original_guard
end Paper7.NativeBoolean.BinaryQuery
