import Paper7.GlobalParityFourTrials

/-! A single list of field-point/dual pairs works for every descriptor of
one public length. Its quantifier precedes all descriptors, including the
empty support. -/
noncomputable section
namespace Paper7.GlobalParityCommonAdvice
open Finset GlobalParityCoordinates GlobalParityDualSampling GlobalParityFourTrials
open scoped BigOperators Classical
variable {K:Type} [Field K] [Fintype K] [Algebra F K]
local instance :Fintype (Dual K):=GlobalParityDualSampling.dualFinite
theorem cube {M:ℕ} (S:Finset (Fin M)) (nonempty:S.Nonempty) (field:2*M≤Fintype.card K):
    2*(no (K:=K) S).card^3≤(Fintype.card (Sample K))^3:=by
  let N:=Fintype.card (Sample K);let a:=(no (K:=K) S).card
  have h:=detect nonempty field;change Fintype.card K*Fintype.card (Dual K)<4*hits S at h
  have sum_:a+(yes (K:=K) S).card=N:=Finset.card_compl_add_card _
  rw [yes_count] at sum_;rw [←Fintype.card_prod] at h
  have sizes:4*a≤3*N:=by change N<4*hits S at h;omega
  have triple:=Nat.pow_le_pow_left sizes 3
  have scaled:64*a^3≤27*N^3:=by simpa only [mul_pow] using triple
  change 2*a^3≤N^3;omega
theorem lists {L M:ℕ} (S:Finset (Fin M)) (field:2*M≤Fintype.card K):
    let t:=3*(L+1);let Raw:=Fin t→Sample K
    2^(L+1)*Fintype.card {v:Raw//S.Nonempty ∧ fails S v}≤Fintype.card Raw:=by
  let t:=3*(L+1);let R:=Fin t→Sample K
  by_cases good:S.Nonempty
  · let A:={x:R//S.Nonempty ∧ fails S x};let B:={x:R//fails S x}
    have same:Fintype.card A=Fintype.card B:=Fintype.card_congr (Equiv.subtypeEquivRight (fun _=>and_iff_right good))
    have all_:Fintype.card B=(no (K:=K) S).card^t:=all_miss S t
    have law:=Nat.pow_le_pow_left (cube S good field) (L+1)
    rw [mul_pow,←pow_mul,←pow_mul] at law
    change 2^(L+1)*Fintype.card A≤Fintype.card R;rw [same,all_,Fintype.card_fun,Fintype.card_fin];exact law
  · have none:IsEmpty {v:R//S.Nonempty ∧ fails S v}:=⟨fun x=>good x.property.1⟩
    simp
theorem simultaneous {I:Type} [Fintype I] (L M:ℕ) (supports:I→Finset (Fin M))
    (bound:Fintype.card I≤2^L) (field:2*M≤Fintype.card K):
    ∃v:Fin (3*(L+1))→Sample K,∀i,(supports i).Nonempty→∃j,answer (supports i) (v j)=1:=by
  let t:=3*(L+1);let R:=Fin t→Sample K
  let Bad (i:I):={v:R//(supports i).Nonempty ∧ fails (supports i) v}
  by_contra no_
  have cover (v:R):∃i,(supports i).Nonempty ∧ fails (supports i) v:=by
    by_contra absent;apply no_;refine ⟨v,?_⟩;intro i present;by_contra missing
    apply absent;refine ⟨i,present,?_⟩;intro j
    rcases bit (answer (supports i) (v j)) with z|one;exact z;exact False.elim (missing ⟨j,one⟩)
  let which (v:R):I:=(cover v).choose
  let f:R→Σi,Bad i:=fun v=>⟨which v,⟨v,(cover v).choose_spec⟩⟩
  have inj:Function.Injective f:=by intro u v eq;exact congrArg (fun z:Σi,Bad i=>z.2.val) eq
  have cnt:=Fintype.card_le_of_injective f inj
  have small:∀i,2^(L+1)*Fintype.card (Bad i)≤Fintype.card R:=fun i=>lists (supports i) field 
  have scaled:2^(L+1)*Fintype.card R≤Fintype.card I*Fintype.card R:=by
    apply (Nat.mul_le_mul_left _ cnt).trans
    rw [Fintype.card_sigma,Finset.mul_sum]
    exact (Finset.sum_le_sum (fun i _=>small i)).trans_eq (by simp)
  have pos:0<Fintype.card R:=Fintype.card_pos
  have h:=Nat.le_of_mul_le_mul_right scaled pos
  rw [pow_succ] at h;have p:=Nat.two_pow_pos L;omega
#print axioms simultaneous
end Paper7.GlobalParityCommonAdvice
end
