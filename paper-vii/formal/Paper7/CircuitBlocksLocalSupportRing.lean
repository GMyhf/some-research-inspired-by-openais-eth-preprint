import Paper7.CircuitBlocksOriginalLocalRing
import Paper7.CircuitBlocksLocalBooleanRing
import Paper7.CircuitBlocksLocalGraphRoot

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem original_support:∃D:Decider,∃a:Fin D.k,∃C e:ℕ,∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g)
    (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool),b≤w+g→∀p0 ell rank:ℕ,
    let S:=(Code.write (GateQueries.circuit p o)).length;let I:=interfaces O p;let N:=S+w+I+p0+ell+rank+1
    ∃t,t≤2^hidden O p j*(C*(N+1)^e) ∧ (device engine2 D a).Output (Scalar.flagFamily false) (Scalar.flagOutput false) ![p0,ell,rank,w+1] (bareQuery O p j o Y) t (C*(N+1)^e) (Scalar.word p0 ell rank (decide (0<amount O p j o Y)).toNat):=by
  obtain ⟨D,a,A,i,counter⟩:=count_device
  let M:=device engine2 D a
  obtain ⟨K,d,render⟩:=M.apply_file (Scalar.flagFamily false) (Scalar.flagOutput false)
  obtain ⟨C,e,budget⟩:=(ringFee A i K d).polynomial
  refine ⟨D,a,C,e,?_⟩;intro w g b O p j o Y labels p0 ell rank
  let S:=(Code.write (GateQueries.circuit p o)).length;let I:=interfaces O p;let n:=S+w+I;let N:=n+p0+ell+rank+1
  let h:=hidden O p j;let W:=A*(n+1)^i;let big:=A*(N+1)^i;let P:=K*(N+1)^d
  let input_:=bareQuery O p j o Y;let num:=amount O p j o Y
  obtain ⟨t,time,previous⟩:=counter O p j o Y labels
  let v:Fin 4→ℕ:=![p0,ell,rank,w+1]
  have params:∀i,v i≤N:=by
    intro i;fin_cases i <;>dsimp [v,N,n] <;>omega
  obtain ⟨z,cost,file⟩:=render v N params input_ _ t W previous
  have tensor:FamilyFile.result (Scalar.flagFamily false) (Scalar.flagOutput false) v (memory (BitStream.low (w+1) num []))=
      Scalar.word p0 ell rank (decide (0<num)).toNat:=Scalar.support_value p0 ell rank _ num (amount_fits O p j o Y)
  rw [tensor] at file
  have widen:W≤big:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [N];omega) i)
  have upper:big+(1+P)≤C*(N+1)^e:=by
    have spec:(ringFee A i K d).eval N=big+(1+P):=by simp only [ringFee,Fee.eval,fee_value];rfl
    rw [←spec];exact budget N
  have lead:t≤2^h*W:=time
  have pos:0<2^h:=pow_pos (by decide) _
  have charge:1+P≤2^h*(1+P):=Nat.le_mul_of_pos_left _ pos
  have total:z≤2^h*(big+(1+P)):=by rw [Nat.mul_add];have hi:=Nat.mul_le_mul_left (2^h) widen;change z≤t+1+P at cost;omega
  have mem:W+P≤C*(N+1)^e:=by omega
  exact ⟨z,total.trans (Nat.mul_le_mul_left _ upper),M.output_wider _ _ _ input_ z (W+P) (C*(N+1)^e) _ mem file⟩

theorem support_at_graph (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (X:Fin (wires O p*2)→Bool):
    ((decide (0<amount O p j o (X∘blockEdge O p j))).toNat:ℤ)=(supportGraph O p o).lval (.inl j) (X∘edgeId O p):=by
  let num:=amount O p j o (X∘blockEdge O p j)
  change ((decide (0<num)).toNat:ℤ)=(if 0<(graph O p o).lval (.inl j) (X∘edgeId O p) then 1 else 0)
  rw [←at_graph];change ((decide (0<num)).toNat:ℤ)=(if 0<(num:ℤ) then 1 else 0)
  by_cases hit:0<num
  · simp [hit]
  · have zero:num=0:=by omega
    simp [zero]

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.original_support
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.support_at_graph
