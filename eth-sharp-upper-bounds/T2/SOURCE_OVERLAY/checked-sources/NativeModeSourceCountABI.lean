import CompactParityCount
import NativeIncidenceQuery

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open NativeIncidenceEnvelope (Query)

def sourceCount (a : Query) : Nat :=
  countEven (fun (A : Finset (Fin a.n)) (i : Fin a.rows.length)=>monomialCount (a.rows.get i) A)

private theorem count_le {A I : Type} [Fintype A] [Fintype I] (y : A → I → Int) :
    countEven y ≤ Fintype.card A := by
  unfold countEven
  rw [← Finset.card_univ]
  apply Finset.card_filter_le

theorem count_card (a : Query) : sourceCount a ≤ 2^a.n := by
  simpa only [sourceCount,Fintype.card_finset,Fintype.card_fin] using
    count_le (fun (A : Finset (Fin a.n)) (i : Fin a.rows.length) => monomialCount (a.rows.get i) A)

theorem count_modulus (a : Query) (n : Nat) (h : a.n≤n) :
    sourceCount a<2^(n+1) := by
  exact (count_card a).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le h))

#print axioms count_card
#print axioms count_modulus
end SharpETH.Compact.NativeSourceCount
