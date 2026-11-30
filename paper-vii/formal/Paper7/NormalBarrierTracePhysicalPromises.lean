import Paper7.NormalBarrierTracePhysicalFieldOrder
import Paper7.NormalBarrierTracePhysicalScale
import Paper7.NormalBarrierBalancedWitnessCircuit

/-! The final physical words are identified with the original count
over Boolean circuit inputs under each strong promise, and with genuine
nonemptiness under the existential affine-flat promise. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Voting.FieldOrder
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape TraceSlices
open CircuitLanguages CircuitEncoding
attribute [local instance] finite
def number (p:Problem):=Scale.number (k p) p.w (last_ p).candidate
theorem accepted_inputs (p:Problem):TraceSlices.accepted (predicate p)=TraceSlices.accepted p.C.eval:=
  Equiv.sum_comp (BalancedWitness.wordField p.w).symm (fun b=>if p.C.eval b then (1:ℕ) else 0)
theorem rescaled (p:Problem) [Fact (Irreducible (divisor p.m))]:
    number p=TraceSlices.result (K p) (ordering p) (predicate p):=by
  rw [number,Scale.number,candidate,TraceSlices.result,card];rfl

theorem hidden (p:Problem) [Fact (Irreducible (divisor p.m))] (r:ℕ) (hw:0<p.w)
    (field:2*((2^r-1)*(p.w-1))<Q p)
    (promise:∃ρ≤r,∃L:X p.w→ₗ[F]X ρ,Function.Surjective L ∧ ∃g:X ρ→Bool,predicate p=g ∘ L):
    number p=TraceSlices.accepted p.C.eval:=by
  obtain ⟨ρ,le,L,onto,g,rep⟩:=promise
  rw [rescaled,←accepted_inputs]
  apply exact_count (K p) (ordering p) (predicate p) L onto g rep hw
  rw [card];exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) le) 1))).trans_lt field
theorem sparse (p:Problem) [Fact (Irreducible (divisor p.m))] (s:ℕ) (hw:0<p.w)
    (field:2*(s*(p.w-1))<Q p) (promise:(spectrum (predicate p)).card≤s):
    number p=TraceSlices.accepted p.C.eval:=by
  rw [rescaled,←accepted_inputs]
  exact sparse_exact (K p) (ordering p) (predicate p) hw s promise ((card p).symm ▸ field)

theorem detects (p:Problem) [Fact (Irreducible (divisor p.m))]:(last_ p).seen=true ↔
    ∃b a:K p,predicate p (probe (K p) b a)=true:=by
  change (prefixes (values p) (Q p)).seen=true↔_
  rw [any_seen];constructor
  · rintro ⟨j,_,found⟩
    obtain ⟨i,_,yes_⟩:=(positive (slice_ p j) (Q p)).mp found
    exact ⟨element p j,element p i,(physical_point p j i) ▸ yes_⟩
  · rintro ⟨b,a,yes_⟩
    let j:Fin (Fintype.card (K p)):=(ordering p).symm b
    let i:Fin (Fintype.card (K p)):=(ordering p).symm a
    have use_b:element p j.val=b:=(numbered p j).symm.trans ((ordering p).apply_symm_apply _)
    have use_a:element p i.val=a:=(numbered p i).symm.trans ((ordering p).apply_symm_apply _)
    refine ⟨j.val,j.isLt.trans_eq (card p),(positive (slice_ p j.val) (Q p)).mpr ⟨i.val,i.isLt.trans_eq (card p),?_⟩⟩
    rw [physical_point,use_b,use_a];exact yes_

theorem flat (p:Problem) [Fact (Irreducible (divisor p.m))] (r:ℕ) (hw:0<p.w)
    (field:(2^r-1)*(p.w-1)<Q p) (promise:(∃x,predicate p x=true)→
      ∃ρ≤r,∃L:X p.w→ₗ[F]X ρ,Function.Surjective L ∧ ∃y,∀x,L x=y→predicate p x=true):
    (last_ p).seen=true ↔ ∃x,p.C.eval x=true:=by
  rw [detects]
  have base:(∃x,predicate p x=true)↔∃x,p.C.eval x=true:=by
    constructor
    · rintro ⟨x,h⟩;exact ⟨(BalancedWitness.wordField p.w).symm x,h⟩
    · rintro ⟨x,h⟩;refine ⟨BalancedWitness.wordField p.w x,?_⟩
      change p.C.eval ((BalancedWitness.wordField p.w).symm (BalancedWitness.wordField p.w x))=true
      rw [Equiv.symm_apply_apply];exact h
  apply Iff.trans _ base;constructor
  · rintro ⟨b,a,h⟩;exact ⟨_,h⟩
  · intro h;obtain ⟨ρ,le,L,onto,y,inside⟩:=promise h
    have bound:(2^ρ-1)*(p.w-1)<Fintype.card (K p):=by
      rw [card];exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) le) 1)).trans_lt field
    exact (flat_detection (K p) (predicate p) hw bound (fun _=>⟨L,onto,y,inside⟩)).mpr h

end Paper7.NormalBarrier.BinaryModulus.Physical.Voting.FieldOrder
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.FieldOrder.hidden
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.FieldOrder.sparse
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.FieldOrder.flat

