import Paper7.NormalBarrierModulusPhysicalLoop
/-! From the original unary degree alone, a fixed ordinary binary machine
emits exactly the low coefficients of the first monic irreducible of
that degree. The outer and inner exponential loops reuse their tapes. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀k,0<k→
    let P:=A*(k+1)^e
    ∃i<2^k,Irreducible (divisor (digits k i)) ∧
      (∀j, j < i → ¬Irreducible (divisor (digits k j))) ∧
      ∃u≤2^(k+k/2)*P,FileCall.Returns D o (Fields.word (tally k)) (Fields.word (RawTape.bits (digits k i))) u P:=by
  obtain ⟨M,m,B,b,loop⟩:=iteration
  let end_:=fun k=>state k (2^k)
  have read_:Prints (fun k=>pair (end_ k) (tally k)) (fun k=>best k (2^k)):=
    (fst_ end_ tally).then_ (snd_ (fun k=>mask k (2^k)) (fun k=>best k (2^k)))
  obtain ⟨D,o,C,c,outer⟩:=callback initial_file read_ M m
  have pay:PolyBound (fun k=>C*(4*k+2)^c+B*(k+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,total⟩:=pay;refine ⟨D,o,A,e,?_⟩;intro k hk
  obtain ⟨i,lt,eq,good,least⟩:=first_modulus k hk
  let Q:=2^(k+k/2);let V:=B*(k+1)^b;let H:=C*((tally k).length+(end_ k).length+1)^c;let P:=A*(k+1)^e
  obtain ⟨t,clock,ok⟩:=loop k hk
  obtain ⟨u,spent,done_⟩:=outer k t V ok
  have ls:(tally k).length=k:=List.length_replicate
  have es:(end_ k).length≤3*k+1:=state_size .. 
  have cost:H+V≤P:=(Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (by rw [ls];omega:(tally k).length+(end_ k).length+1≤4*k+2) _)) V).trans (total k)
  have qpos:0<Q:=by dsimp only [Q];positivity
  have paid:u≤Q*P:=calc
    u≤H+t:=spent
    _≤Q*H+Q*V:=Nat.add_le_add (Nat.le_mul_of_pos_left _ qpos) clock
    _≤Q*P:=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ cost
  rw [eq,←packed_bits] at done_
  exact ⟨i,lt,good,least,u,paid,space_mono done_ cost⟩
end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search.original

