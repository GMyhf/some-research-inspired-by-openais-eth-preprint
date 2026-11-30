import Paper7.WordMultiTapeScatteredInput
import Paper7.NativeBinaryMemory

namespace Paper7.WordSimulation.MultiTape.ScatteredInput
open NativeBinary

theorem field_list (f : Field ℕ) (raw : ℤ→Bool) (xs : List Bool) (length_ : xs.length=f.length)
    (at_ : ∀i : Fin xs.length,raw (f.index i.val)=xs.get i) (z : ℤ) :
    f.read raw z=memory xs z:=by
  unfold Field.read
  by_cases inside : 0≤z ∧ z<(f.length:ℤ)
  · rw [if_pos inside]
    have hi : z.toNat<xs.length:=by omega
    let i:Fin xs.length:=⟨z.toNat,hi⟩
    have equal : (i.val:ℤ)=z:=Int.toNat_of_nonneg inside.1
    rw [at_ i,←equal]
    exact (memory_at xs i).symm
  · rw [if_neg inside]
    exact (memory_blank xs z (by omega)).symm

theorem field_bits (f : Field ℕ) (raw : ℤ→Bool) (bits : Fin f.length→Bool)
    (at_ : ∀i,raw (f.index i.val)=bits i) (z : ℤ) :
    f.read raw z=memory (List.ofFn bits) z:=by
  apply field_list f raw (List.ofFn bits) (List.length_ofFn) _ z
  intro i
  simpa only [List.get_eq_getElem,List.getElem_ofFn] using at_ ⟨i.val,by simpa using i.isLt⟩

#print axioms field_list
end Paper7.WordSimulation.MultiTape.ScatteredInput
