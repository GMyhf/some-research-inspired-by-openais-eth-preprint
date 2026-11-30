import Paper7.CircuitBlocksD2ReplyOffsets
import Paper7.AlgebraPermissionExposedOriginalCount
import Paper7.CircuitBlocksBoundaryPrefix

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary CircuitLanguages.Preparation

theorem pair_bit (xs:List Bool) (i:ℕ) (small:i<xs.length):
    memory (Scratch.Map.pairs xs) (2*i+1:ℕ)=memory xs (i:ℕ):=by
  induction xs generalizing i with
  | nil=>simp at small
  | cons x xs ih=>
    cases i with
    | zero=>exact (memory_at (Scratch.Map.pairs (x::xs)) ⟨1,by rw [Scratch.Map.pairs_size];simp;omega⟩).trans (memory_at (x::xs) ⟨0,by simp⟩).symm
    | succ i=>
      have ax:Scratch.Map.pairs (x::xs)=[true,x]++Scratch.Map.pairs xs:=rfl
      rw [ax,show 2*(i+1)+1=[true,x].length+(2*i+1) from by simp;omega,PermissionExposedOriginalCount.appended,ih i (by simpa using small)]
      simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_comm 1 i,List.cons_append,List.nil_append] using (PermissionExposedOriginalCount.appended [x] xs i).symm

theorem growing (n v:ℕ) (c:ℕ→ℕ→ℕ) (q:ℕ):gathered n v c (q+1)=gathered n v c q++
    (if odd q then Scratch.Map.record (body n v c q) else []):=by
  simp only [gathered,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem prefix_file (n v:ℕ) (c:ℕ→ℕ→ℕ) (Q q:ℕ) (small:q≤Q):
    ∃xs,gathered n v c Q=gathered n v c q++xs:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le small
  induction d with
  | zero=>exact ⟨[],by simp⟩
  | succ d ih=>obtain ⟨xs,eq⟩:=ih (by omega);rw [←Nat.add_assoc,growing,eq,List.append_assoc];exact ⟨_,rfl⟩

theorem body_at (n v:ℕ) (c:ℕ→ℕ→ℕ) (q r t:ℕ) (row:r<1+v*(q-2)) (bit:t<n):
    memory (body n v c q) (r*n+t:ℕ)=(c q r).testBit (n-1-t):=by
  let L:=1+v*(q-2);let m:=memory (body n v c q)
  have control:=NativeMoment.blocks_field n L 0 r (fun j=>(BitStream.low n (c q j) []).reverse)
    (fun _=>by simp [BitStream.low_length]) m row (memory_view (body n v c q))
  change view m (0+n*r) n=(BitStream.low n (c q r) []).reverse at control
  rw [Nat.zero_add,Nat.mul_comm n r,low_digits,NativePublicBinary.reverse_ofFn] at control
  have h:=view_field m (r*n) n _ control ⟨t,bit⟩
  change m (r*n+t:ℕ)=(c q r).testBit (Fin.rev (⟨t,bit⟩:Fin n)).val at h
  rw [Fin.val_rev] at h
  change m (r*n+t:ℕ)=(c q r).testBit (n-(t+1)) at h
  exact h.trans (congrArg (c q r).testBit (by omega))

theorem source_bit (n v:ℕ) (c:ℕ→ℕ→ℕ) (Q q r t:ℕ) (small:q<Q) (prime:odd q=true)
    (row:r<1+v*(q-2)) (bit:t<n):
    let j:=before n v q+(2*(r*n+t)+1)
    j<(gathered n v c Q).length ∧ memory (gathered n v c Q) j=(c q r).testBit (n-1-t):=by
  let xs:=body n v c q;let k:=r*n+t
  have len:xs.length=(1+v*(q-2))*n:=by dsimp only [xs];rw [body,NativeMoment.index_length]
  have rb:(r+1)*n≤xs.length:=by rw [len];exact Nat.mul_le_mul_right n row
  have kr:k<xs.length:=by rw [Nat.succ_mul] at rb;dsimp [k];omega
  obtain ⟨rest,full⟩:=prefix_file n v c Q (q+1) small
  have at_:gathered n v c Q=gathered n v c q++(Scratch.Map.record xs++rest):=by
    rw [full,growing,if_pos prime,List.append_assoc]
  have plen:(Scratch.Map.pairs xs).length=2*xs.length:=Scratch.Map.pairs_size xs
  have recordLen:(Scratch.Map.record xs).length=2*xs.length+1:=by rw [Scratch.Map.record,List.length_append,plen];rfl
  dsimp only
  constructor
  · rw [at_,List.length_append,List.length_append,gathered_length,recordLen];change _+(2*k+1)<_;omega
  · rw [at_,←gathered_length n v c q,PermissionExposedOriginalCount.appended]
    have exists_:2*k+1<(Scratch.Map.record xs).length:=by omega
    have prefix_:memory (Scratch.Map.record xs++rest) (2*k+1:ℕ)=memory (Scratch.Map.record xs) (2*k+1:ℕ):=Emit.source_prefix _ _ _ exists_
    have pair_:memory (Scratch.Map.record xs) (2*k+1:ℕ)=memory (Scratch.Map.pairs xs) (2*k+1:ℕ):=Emit.source_prefix _ _ _ (by omega)
    exact prefix_.trans (pair_.trans ((pair_bit xs k kr).trans (body_at n v c q r t row bit)))

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.source_bit

