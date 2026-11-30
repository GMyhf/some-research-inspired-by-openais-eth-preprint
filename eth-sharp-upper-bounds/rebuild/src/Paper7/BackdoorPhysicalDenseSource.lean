import Paper7.BackdoorPhysicalPairFiles
import Paper7.QuadraticVerifierPhysicalOriginalFile
import Paper7.CircuitBlocksLocalExtractJoined

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafFile
open RankReduction RankReduction.Physical RankReduction.Physical.Relay NativeBinary
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

def dense (qs:List (Poly n)):=RawFamily.binarySource (by decide:2≤252) (parameters n qs.length) (Physical.raw qs)

theorem dense_output (qs:List (Poly n)):
    FamilyFile.result Relay.program Relay.outputs (parameters n qs.length) (memory (Physical.raw qs))=
      Relay.binary (exchange (Tape.summary (reduce n qs))):=by
  let v:=parameters n qs.length;let old:=memory (Physical.raw qs)
  have bank:Bank old (qs.length*polyCells n) 0 qs:=by
    intro i j hj;have bound:=Nat.mul_le_mul_right (polyCells n) (Nat.succ_le_of_lt i.isLt);rw [Nat.succ_mul] at bound
    refine ⟨by omega,?_⟩
    simpa only [Nat.zero_add,entry,List.getElem?_eq_getElem i.isLt,Option.getD_some] using original_bit qs i.val i.isLt j hj
  let m:=rows 0 old ((Physical.Layout.complete dimT rowT).rows v)
  have gen:=Relay.obtained dimT rowT v old
  change FamilyFile.result Relay.program Relay.outputs v old=Relay.binary (exchange (Physical.Layout.readFile m n qs.length n 0)) at gen
  have read_:=Physical.Layout.interpreted m n qs.length 0 n qs rfl (Physical.Layout.computed dimT rowT v qs old rfl rfl bank)
  rw [read_,Physical.source_result] at gen;exact gen

theorem raw_length (qs:List (Poly n)):(Physical.raw qs).length=qs.length*polyCells n:=by
  induction qs with
  | nil=>simp [Physical.raw]
  | cons x qs ih=>change (Tape.encode x++Physical.raw qs).length=(qs.length+1)*polyCells n
                  rw [List.length_append,Tape.encode_length,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem dense_size (qs:List (Poly n)):(dense qs).1=8*(n+qs.length+qs.length*polyCells n+1):=by
  let v:=parameters n qs.length
  change (RawFamily.file v (Physical.raw qs)).length*8=_
  have hdr:(RawFamily.header v 2 le_rfl).length=n+qs.length:=by simp only [RawFamily.header,List.length_append,List.length_replicate,List.length_nil,Nat.zero_add];rfl
  simp only [RawFamily.file,List.length_append,List.length_map,List.length_cons,List.length_nil,hdr,raw_length];omega

theorem dense_bound (qs:List (Poly n)):(dense qs).1+1≤64*(n+qs.length+1)^3:=by
  let N:=n+qs.length+1;let r:=qs.length
  have nn:n≤N:=by dsimp [N];omega
  have rr:r≤N:=by dsimp [r,N];omega
  have pos:1≤N:=by dsimp [N];omega
  have sq:=Nat.mul_le_mul nn nn;have lo:N≤N*N:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N pos
  have hi:N*N≤N*N*N:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N*N) pos
  have one:=Nat.mul_le_mul rr nn;have last:=Nat.mul_le_mul rr sq
  rw [dense_size,polyCells,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  change 8*(n+r)+8*(r*(1+n+n*n))+8+1≤64*N^3
  rw [show r*(1+n+n*n)=r+r*n+r*(n*n) by ring]
  have assoc:N*(N*N)=N*N*N:=(Nat.mul_assoc ..).symm;rw [assoc] at last
  rw [pow_succ,pow_two];omega

theorem preparation:
    ∃D:Decider,∃o:Fin D.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃C e:ℕ,
      PrintsWithin D o f (fun n=>C*(n+1)^e) ∧ ∀{n:ℕ} (qs:List (Poly n)),
        f (dense qs)=Fields.word (Relay.binary (exchange (Tape.summary (reduce n qs)))):=by
  obtain ⟨D,o,f,C,e,clock,contents⟩:=pair_file (by decide:2≤252) Relay.program (Walsh.successor rowT) (Relay.columns dimT) (Relay.plan dimT rowT)
  refine ⟨D,o,f,C,e,clock,?_⟩;intro n qs
  exact (contents (parameters n qs.length) (Physical.raw qs)).trans (congrArg Fields.word (dense_output qs))

end Paper7.QuadraticVerifier.BackdoorCount.LeafFile
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafFile.preparation
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafFile.dense_bound
