import Paper7.CircuitFeedbackEvaluationProducts
import Paper7.CircuitFeedbackEvaluationRegions

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry
open scoped BigOperators

def packed (H a r:ℕ):ℕ:=2^H*a+r
theorem split (m:ℤ→Bool) (pos K H a r:ℕ) (small:r<2^H) (num:Number m pos (H+K) (packed H a r)):
    Number m pos H r ∧ Number m (pos+H) K a:=by
  constructor
  · intro i;have bit:=num ⟨i.val,by have:=i.isLt;omega⟩
    simpa only [packed,Nat.testBit_two_pow_mul_add a small,i.isLt,if_true] using bit
  · intro i;have bit:=num ⟨H+i.val,Nat.add_lt_add_left i.isLt H⟩
    have ne:¬H+i.val<H:=by omega
    simpa only [packed,Nat.testBit_two_pow_mul_add a small,ne,if_false,Nat.add_sub_cancel_left,Nat.add_assoc] using bit

theorem packed_lt (K H a r:ℕ) (ar:a<2^K) (rr:r<2^H):packed H a r<2^(H+K):=by
  rw [packed,pow_add];have less:=Nat.mul_le_mul_left (2^H) ar
  rw [Nat.mul_succ] at less;omega

theorem packed_next (H a r:ℕ) (end_:r+1=2^H):packed H a r+1=packed H (a+1) 0:=by
  simp only [packed,Nat.mul_add,Nat.mul_one,Nat.add_zero];omega
theorem terminal (K H a r:ℕ) (aa:a<2^K) (rr:r<2^H):
    (packed H a r+1=2^(H+K)) ↔ r+1=2^H ∧ a+1=2^K:=by
  constructor
  · intro yes
    by_cases end_:r+1=2^H
    · rw [packed_next H a r end_,packed,Nat.add_zero,pow_add] at yes
      exact ⟨end_,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) yes⟩
    · have lt:r+1<2^H:=by omega
      have strict:=packed_lt K H a (r+1) aa lt
      change 2^H*a+r+1=2^(H+K) at yes;change 2^H*a+(r+1)<2^(H+K) at strict;omega
  · rintro ⟨end_,last_⟩;rw [packed_next H a r end_,packed,Nat.add_zero,last_,pow_add]

theorem products (p:Graph w g) (X:Cut w g) (o:Fin g) (a H:ℕ):
    (∏i∈Finset.range (w+g+1),tally p X o (region w g i) a (2^H))=product p X o a H:=by
  rw [←Fin.prod_univ_eq_prod_range]
  exact ((regionOrder (w:=w) (g:=g)).symm.prod_comp (fun b=>tally p X o b a (2^H)))
theorem transition (p:Graph w g) (X:Cut w g) (o:Fin g) (a H:ℕ):
    total p X o (a+1) H=total p X o a H+(if a<2^visible X then product p X o a H else 0):=
  Finset.sum_range_succ _ _
theorem output_limit (p:Graph w g) (o:Fin g):Nat.card {x:Fin w→Bool//p.run (Gate.value x) o=true}≤2^w:=by
  classical
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    (Fintype.card_subtype_le (fun x:Fin w→Bool=>p.run (Gate.value x) o=true))

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.terminal
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.products
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.output_limit

