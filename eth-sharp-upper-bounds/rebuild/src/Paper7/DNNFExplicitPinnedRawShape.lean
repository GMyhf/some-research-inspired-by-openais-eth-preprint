import Paper7.DNNFExplicitPinnedSignLocations
import Paper7.NativeBinaryPrefixMemory

/-! The true header delimiter and the first nonunit row are recoverable
from the bytes alone, also when the entire edge suffix is empty. -/
namespace Paper7.DNNF.Explicit.PinnedFile
open NativeBinary
def offset (b j:ℕ):=3*b+1+j*(b+3)
def headed (m:ℤ→Bool) (b:ℕ):Prop:=(∀j:ℕ,j<b→m j=true) ∧ m b=false
def unitTag (m:ℤ→Bool) (b j:ℕ):Prop:=m (offset b j)=true ∧ m (offset b j+1:ℕ)=false

theorem nat_cell (xs:List Bool) (i:ℕ):memory xs i=xs[i]?.getD false:=by
  simp [memory,WordSimulation.MultiTape.Streaming.sym]
theorem header_size (N:ℕ):(heading N).length=3*digits N+1:=by
  simp [heading,CircuitEncoding.Code.field_length];omega
theorem row_start (N j:ℕ) (z:Fin (N*N)→Bool):
    (heading N++unitHead (digits N) z j).length=offset (digits N) j:=by
  rw [List.length_append,header_size,unit_size];rfl

variable (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool)
theorem header_at:headed (memory (file N z)) (digits N):=by
  have eq:=compact_units N z
  let tail:=CircuitEncoding.Code.field (digits N) (N*N)++CircuitEncoding.Code.field (digits N) (bound N)++
    unitHead (digits N) z (N*N)++(Printed.entries N).flatMap (pairBits N (digits N))
  have split:file N z=List.replicate (digits N) true++false::tail:=by
    rw [eq];simp only [heading,tail,List.append_assoc,List.cons_append,List.nil_append]
  rw [split];constructor
  · intro j hj
    rw [prefix_memory _ _ _ (by simpa using hj),nat_cell,List.getElem?_eq_getElem (by simpa using hj)]
    simp
  · simp [nat_cell]

theorem unique_header (b:ℕ):headed (memory (file N z)) b ↔ b=digits N:=by
  constructor
  · intro h;have a:=header_at N z
    rcases lt_trichotomy b (digits N) with lo|eq|hi
    · exact False.elim (Bool.noConfusion ((a.1 b lo).symm.trans h.2))
    · exact eq
    · exact False.elim (Bool.noConfusion ((h.1 _ hi).symm.trans a.2))
  · rintro rfl;exact header_at N z

theorem pin_row (i:Fin (N*N)):
    unitTag (memory (file N z)) (digits N) i.val ∧
    memory (file N z) (offset (digits N) i.val+2:ℕ)=z i:=by
  let pre:=heading N++unitHead (digits N) z i.val
  have spl:file N z=pre++[true,false]++(z i::suffix N z i.val):=split_at N z i
  rw [List.append_assoc] at spl
  have p:pre.length=offset (digits N) i.val:=row_start .. 
  have t (k:ℕ):memory (file N z) (offset (digits N) i.val+k:ℕ)=
      memory ([true,false]++(z i::suffix N z i.val)) k:=by
    rw [spl,←p];exact suffix_memory .. 
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [Nat.add_zero] using t 0
  · exact t 1
  · exact t 2

theorem end_units:¬unitTag (memory (file N z)) (digits N) (N*N):=by
  let pre:=heading N++unitHead (digits N) z (N*N)
  let rest:=(Printed.entries N).flatMap (pairBits N (digits N))
  have t (k:ℕ):memory (file N z) (offset (digits N) (N*N)+k:ℕ)=memory rest k:=by
    rw [compact_units,←row_start N (N*N) z];exact suffix_memory ..
  intro H
  rcases H with ⟨x,y⟩
  have a:memory rest 0=true:=(t 0).symm.trans (by simpa using x)
  have b:memory rest 1=false:=(t 1).symm.trans y
  cases eq:Printed.entries N with
  | nil=>simp [rest,eq] at a;exact Bool.noConfusion a
  | cons e es=>simp [rest,eq,pairBits] at b;exact Bool.noConfusion b

theorem consecutive (i:ℕ):(∀ j : ℕ, j < i+1 → unitTag (memory (file N z)) (digits N) j) ↔ i<N*N:=by
  constructor
  · intro h;by_contra! out;exact end_units N z (h _ (by omega))
  · intro small j hj;exact (pin_row N z ⟨j,by omega⟩).1

theorem raw_lengths:digits N<(file N z).length ∧ N*N≤(file N z).length:=by
  have low:offset (digits N) (N*N)≤(file N z).length:=by
    rw [compact_units,←row_start N (N*N) z];simp only [List.length_append];omega
  have le:N*N≤N*N*(digits N+3):=by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N*N) (show 1≤digits N+3 by omega)
  unfold offset at low;omega

end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.consecutive
