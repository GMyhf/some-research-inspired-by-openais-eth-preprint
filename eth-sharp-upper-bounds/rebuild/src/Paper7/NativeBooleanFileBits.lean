import Paper7.NativeBinaryMemory
import Mathlib.Data.Fin.Tuple.Basic

namespace Paper7.NativeBinary

def fileBits (xs : List Bool) (n : ℕ) (len : xs.length=n) : Fin n→Bool:=
  fun i=>xs.get ⟨i.val,by rw [len];exact i.isLt⟩

theorem file_bits (xs : List Bool) (n : ℕ) (len : xs.length=n) : List.ofFn (fileBits xs n len)=xs := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using len.symm
  · intro i hi hj
    simp only [List.getElem_ofFn,fileBits,List.get_eq_getElem]

theorem file_bits_at (xs : List Bool) (n : ℕ) (len : xs.length=n) (i : Fin n) :
    fileBits xs n len i=memory xs i.val := by
  exact (memory_at xs ⟨i.val,by rw [len];exact i.isLt⟩).symm

#print axioms file_bits
end Paper7.NativeBinary
