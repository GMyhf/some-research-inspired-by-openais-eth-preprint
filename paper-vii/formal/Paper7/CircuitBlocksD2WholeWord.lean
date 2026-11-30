import Paper7.CircuitBlocksD2RootAdapter

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def lowFile (p ell:ℕ) (c:ℕ→ℕ):List Bool:=NativeMoment.blocks ell (fun j=>BitStream.low p (c j) [])

theorem lowFile_size (p ell:ℕ) (c:ℕ→ℕ):(lowFile p ell c).length=p*ell:=by
  rw [lowFile,NativeMoment.blocks_length p ell _ (fun _=>by rw [BitStream.low_length,List.length_nil,Nat.add_zero]),Nat.mul_comm]

theorem lowFile_fields (p ell:ℕ) (c:ℕ→ℕ):firstWords (memory (lowFile p ell c)) p ell 1 c:=by
  intro j hj
  have h:=NativeMoment.blocks_field p ell 0 j (fun j=>BitStream.low p (c j) [])
    (fun _=>by rw [BitStream.low_length,List.length_nil,Nat.add_zero]) (memory (lowFile p ell c)) hj (memory_view _)
  simpa only [Nat.zero_add,Nat.mul_one] using h

def itemRoom (N:ℕ):ℕ:=
  let Q:=NativeD2ReplySource.count N;(N+N+Q+(N+1)+(1+N*Q)+N+1)*8

theorem item_fits (B M l r q:ℕ) (xs:List Bool) (hit:q<NativeD2ReplySource.count B):
    (source M l r q xs).1≤ itemRoom (original B M l r xs).1:=by
  let N:=(original B M l r xs).1
  have size:N=(B+M+l+r+xs.length+xs.length+1)*8:=original_length ..
  have Q:NativeD2ReplySource.count B≤NativeD2ReplySource.count N:=by
    apply Nat.add_le_add_right;unfold NormalBarrier.Isolation.cap
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have lengths:(l+r)*(q-2)≤N*NativeD2ReplySource.count N:=Nat.mul_le_mul (by omega) (by omega)
  rw [source_length];unfold itemRoom
  apply Nat.mul_le_mul_right;change _≤N+N+NativeD2ReplySource.count N+(N+1)+(1+N*NativeD2ReplySource.count N)+N+1;omega

theorem indexed_sum (qs:List ℕ) (cost work:ℕ→ℕ) (A:ℕ) (h:∀q∈qs,cost q≤A):
    (qs.map (fun q=>cost q+work q)).sum≤qs.length*A+(qs.map work).sum:=by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    have first:=h q List.mem_cons_self
    have rest:=ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega

def finalFee (C d A i N:ℕ):ℕ:=C*(N+1)^d+6*(NativeD2ReplySource.count N*(A*(itemRoom N+1)^i))

theorem final_polynomial (C d A i:ℕ):∃J k:ℕ,∀N,finalFee C d A i N≤J*(N+1)^k:=by
  change PolyBound (finalFee C d A i)
  unfold finalFee itemRoom NativeD2ReplySource.count NormalBarrier.Isolation.cap
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.lowFile_fields
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.final_polynomial

