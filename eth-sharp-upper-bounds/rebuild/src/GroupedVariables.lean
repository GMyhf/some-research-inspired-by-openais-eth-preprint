import SparseIncidence
import VariableEntry

/-!
# Factoring the variable-side monomial weight across real groups
-/
namespace SharpETH.Compact
open scoped BigOperators
variable {V B R : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [CommSemiring R]

theorem grouped_free_exponent (bucket : V → B) (declared selected : Finset V)
    (h : selected ⊆ declared) :
    (∑ b, ((blockSupport bucket declared b).card - (blockSupport bucket selected b).card)) =
      declared.card - selected.card := by
  have hp (b : B) :
      (blockSupport bucket selected b).card ≤ (blockSupport bucket declared b).card :=
    Finset.card_le_card (fun v hv => (mem_blockSupport ..).mpr
      ⟨h ((mem_blockSupport ..).mp hv).1,(mem_blockSupport ..).mp hv |>.2⟩)
  have hsum :
      (∑ b, ((blockSupport bucket declared b).card - (blockSupport bucket selected b).card)) +
        (∑ b, (blockSupport bucket selected b).card) =
      ∑ b, (blockSupport bucket declared b).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => Nat.sub_add_cancel (hp b))
  rw [blocks_card_sum, blocks_card_sum] at hsum
  omega

theorem grouped_variable_weight (bucket : V → B) (declared selected : Finset V)
    (h : selected ⊆ declared) :
    (∏ b, (2:R)^((blockSupport bucket declared b).card -
      (blockSupport bucket selected b).card)) =
    (2:R)^(declared.card-selected.card) := by
  rw [Finset.prod_pow_eq_pow_sum, grouped_free_exponent bucket declared selected h]

#print axioms grouped_free_exponent
#print axioms grouped_variable_weight
end SharpETH.Compact

