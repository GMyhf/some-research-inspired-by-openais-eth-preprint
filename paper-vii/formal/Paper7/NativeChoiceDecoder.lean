import Paper7.NativeChoiceFrequency

/-! Accepted rectangular code arrays have exactly one original legal
choice vector, with precisely the original dependent exponent address. -/
namespace Paper7.NativeChoiceFrequency
open NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
open scoped BigOperators

set_option maxHeartbeats 800000

theorem rectangular (R K c:ℕ) (pos:0<c) (bound:c≤R*K):
    ∃(r:Fin R) (k:Fin K),c=NativePublicChoice.code K r.val k.val:=by
  have kp:0<K:=by
    by_contra no
    have zero:K=0:=by omega
    rw [zero,Nat.mul_zero] at bound
    omega
  have low:c-1<R*K:=by omega
  have rsmall:(c-1)/K<R:=by apply (Nat.div_lt_iff_lt_mul kp).mpr;exact low
  have ksmall:(c-1)%K<K:=Nat.mod_lt _ kp
  refine ⟨⟨(c-1)/K,rsmall⟩,⟨(c-1)%K,ksmall⟩,?_⟩
  have split:=Nat.mod_add_div (c-1) K
  change c=1+((c-1)/K)*K+(c-1)%K
  rw [Nat.mul_comm ((c-1)/K) K]
  omega

theorem accepted_decode {M B groups d K:ℕ} {s:Symbols B groups}
    (β:Address s d K) (p:Fin B) (g:Fin groups) (codes:Fin M→ℕ)
    (bounded:∀i,codes i≤2^(d+1)*K)
    (counts:∀(r:Tile d) (k:Fin K),count codes (NativePublicChoice.code K r.val k.val)=
      NativeOriginalSourceFactors.dense β p g r k):
    ∃!pick:Fin M→Option (Target s p g d K),
      (∀i,NativeChosenRow.choiceCode (pick i)=codes i) ∧ ModeChoices.degreeOf pick=β p g:=by
  classical
  have legal:∀i:Fin M,∃u:Option (Target s p g d K),NativeChosenRow.choiceCode u=codes i:=by
    intro i
    by_cases zero:codes i=0
    · exact ⟨none,zero.symm⟩
    · obtain ⟨r,k,code⟩:=rectangular (2^(d+1)) K (codes i) (by omega) (bounded i)
      have cross:Crossing s p g r:=by
        by_contra off
        have positive:=count_positive codes (NativePublicChoice.code K r.val k.val) i code
        have empty:count codes (NativePublicChoice.code K r.val k.val)=0:=by
          rw [counts,NativeOriginalSourceFactors.dense,dif_neg off]
        omega
      exact ⟨some (⟨r,cross⟩,k),code.symm⟩
  choose pick hp using legal
  have correct:ModeChoices.degreeOf pick=β p g:=by
    apply (degree_iff β p g pick).mpr
    intro r k
    have source:NativeChosenRow.choiceCode∘pick=codes:=funext hp
    rw [source]
    exact counts r k
  refine ⟨pick,⟨hp,correct⟩,?_⟩
  intro other hother
  funext i
  exact NativeChosenRow.code_injective ((hother.1 i).trans (hp i).symm)

#print axioms rectangular
#print axioms accepted_decode
end Paper7.NativeChoiceFrequency
