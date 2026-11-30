import Paper7.CircuitBlocksD2RecordedInteger
import Paper7.CircuitBlocksD2PrimeController
import Paper7.NativeD2ReplyCost

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem original_length (B M l r:ℕ) (xs:List Bool):
    (original B M l r xs).1=(B+M+l+r+xs.length+xs.length+1)*8:=by
  change (RawFamily.file (commandArgs B M l r xs.length) xs).length*8=_
  simp only [RawFamily.file,RawFamily.header,commandArgs,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add]
  rfl

def replyRoom (N:ℕ):ℕ:=let Q:=NormalBarrier.Isolation.cap N+1;Q*(2*((N+1)*(1+N*Q))+1)

theorem reply_fits (B M l r:ℕ) (xs:List Bool) (c:ℕ→ℕ→ℕ):
    (Scratch.Map.media (body (M+1) (l+r) c) (primes B)).length≤replyRoom (original B M l r xs).1:=by
  let N:=(original B M l r xs).1;let V:=l+r;let Q:=NativeD2ReplySource.count B
  have orig:N=(B+M+l+r+xs.length+xs.length+1)*8:=original_length ..
  have limit:B≤N ∧ M≤N ∧ V≤N:=by dsimp [V];omega
  have large:Q≤NormalBarrier.Isolation.cap N+1:=by
    apply Nat.add_le_add_right;unfold NormalBarrier.Isolation.cap
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have width:sectionSize (M+1) V Q≤2*((N+1)*(1+N*(NormalBarrier.Isolation.cap N+1)))+1:=by
    unfold sectionSize;apply Nat.add_le_add_right;apply Nat.mul_le_mul_left;apply Nat.mul_le_mul (by omega)
    exact Nat.add_le_add_left (Nat.mul_le_mul limit.2.2 (by omega)) 1
  rw [←actual_records]
  exact (uniform_room (M+1) V Q c).trans (Nat.mul_le_mul large width)

theorem media_budget {J:Type} (qs:List J) (f:J→Input) (g:J→List Bool) (T:J→ℕ):
    (qs.map (fun q=>7*(f q).1+6*T q+4*(g q).length+15)).sum≤
      15*(Scratch.Map.media (fun q=>Fields.bits (f q)) qs).length+4*(Scratch.Map.media g qs).length+6*(qs.map T).sum:=by
  induction qs with
  | nil=>simp [Scratch.Map.media,Scratch.Map.records]
  | cons q qs ih=>
    simp only [Scratch.Map.media,Scratch.Map.records,List.map_cons,List.flatMap_cons,List.sum_cons,List.length_append,
      Scratch.Map.record,Scratch.Map.pairs_size,List.length_singleton,Fields.bits,List.length_ofFn] at ih ⊢
    omega

def overhead (A i H j K e N:ℕ):ℕ:=
  let front:=A*(N+1)^i;let env:=N+front;let replies:=replyRoom N
  let paired:=2*replies+1+env
  front+1+(3*env+5+1+(H*(env+1)^j+1+(15*env+4*replies+2))+1+(5*replies+2*env+6))+1+K*(paired+1)^e

theorem overhead_polynomial (A i H j K e:ℕ):∃C d:ℕ,∀N,overhead A i H j K e N≤C*(N+1)^d:=by
  change PolyBound (overhead A i H j K e)
  unfold overhead replyRoom NormalBarrier.Isolation.cap
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.reply_fits
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.overhead_polynomial

