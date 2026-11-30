import Paper7.GlobalParityCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Exact finite sample-space counting for a single random parity
test, using every multiplicity. The randomness is a field point and
an independent uniform linear functional of the genuine binary field. -/
noncomputable section
namespace Paper7.GlobalParityDualSampling
open Finset GlobalParityCoordinates GlobalParityWitnessPolynomial
open scoped Classical BigOperators
variable {K:Type*} [Field K] [Fintype K] [Algebra F K]
abbrev Dual (K:Type*) [Field K] [Algebra F K]:=Module.Dual F K
local instance dualFinite:Fintype (Dual K):=Fintype.ofInjective (fun x:Dual K=>(x:K→F)) DFunLike.coe_injective
def score (x:K):ℕ:=∑b:Dual K,(b x).val
theorem fair {x:K} (live:x≠0):2*score x=Fintype.card (Dual K):=by
  have nonzero_:∃b:Dual K,b x≠0:=by
    by_contra! h;exact live ((Module.forall_dual_apply_eq_zero_iff F x).mp h)
  obtain ⟨w,hw⟩:=nonzero_
  have w1:w x=1:=(bit (w x)).resolve_left hw
  let e:Equiv.Perm (Dual K):=Equiv.addRight w
  have plus (b:Dual K):(b x).val+((e b) x).val=1:=by
    change (b x).val+(b x+w x).val=1
    rw [w1];rcases bit (b x) with h|h <;> rw [h] <;> rfl
  have both:(∑b:Dual K,(b x).val)+(∑b:Dual K,((e b) x).val)=Fintype.card (Dual K):=by
    rw [←Finset.sum_add_distrib];simp only [plus,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  have rep:=Equiv.sum_comp e (fun b:Dual K=>(b x).val)
  change 2*(∑b:Dual K,(b x).val)=_;omega
theorem zero_ :score (0:K)=0:=by simp [score]
def hits {M:ℕ} (S:Finset (Fin M)):ℕ:=
  ∑z:K,∑b:Dual K,((count_ S (fun i=>b (z^i.val)):F)).val
theorem hit_formula {M:ℕ} (S:Finset (Fin M)):
    hits (K:=K) S=∑z:K,score ((characteristic S).eval z):=by
  simp only [hits,gb6,score]
theorem miss_empty {M:ℕ}:hits (K:=K) (∅:Finset (Fin M))=0:=by simp [hits,count_]
theorem successes {M:ℕ} (S:Finset (Fin M)):
    2*hits (K:=K) S=(Fintype.card K-(zeros (K:=K) S).card)*Fintype.card (Dual K):=by
  let good:=univ.filter (fun z:K=>(characteristic S).eval z≠0)
  have partition:(zeros (K:=K) S).card+good.card=Fintype.card K:=by
    simpa only [zeros,good,card_univ] using filter_card_add_filter_neg_card_eq_card (s:=(univ:Finset K)) (fun z=>(characteristic S).eval z=0)
  have each (z:K):2*score ((characteristic S).eval z)=
      if (characteristic S).eval z≠0 then Fintype.card (Dual K) else 0:=by
    by_cases ez:(characteristic S).eval z=0
    · simp [ez,zero_]
    · rw [if_pos ez];exact fair ez
  rw [hit_formula,Finset.mul_sum]
  simp_rw [each]
  rw [←Finset.sum_filter]
  change (∑_∈good,Fintype.card (Dual K))=_
  rw [Finset.sum_const,smul_eq_mul,show Fintype.card K-(zeros (K:=K) S).card=good.card by omega]
theorem detect {M:ℕ} {S:Finset (Fin M)} (nonempty:S.Nonempty) (size:2*M≤Fintype.card K):
    Fintype.card K*Fintype.card (Dual K)<4*hits (K:=K) S:=by
  have h:=roots_bound (K:=K) nonempty
  have m:0<M:=by obtain ⟨x,_⟩:=nonempty;exact Nat.zero_lt_of_lt x.isLt
  have twice:=successes (K:=K) S
  have bound:Fintype.card K<2*(Fintype.card K-(zeros (K:=K) S).card):=by omega
  have positive:0<Fintype.card (Dual K):=Fintype.card_pos
  have strict:=Nat.mul_lt_mul_of_pos_right bound positive
  rw [Nat.mul_assoc,←twice] at strict;omega

#print axioms successes
#print axioms detect
end Paper7.GlobalParityDualSampling
end
