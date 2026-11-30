import Paper7.AlgebraSwitchRank
import Paper7.AlgebraGridGraph
import Mathlib.Data.Nat.Choose.Sum

/-! The zero-or-one decision minor, its exact binomial size, and
the termwise signed-price bound under an arbitrary integral decoder
which is only required to be correct on that promise. -/

namespace Paper7.DecisionMinor
open Finset SwitchRank SeparatedRank GraphTensor
open scoped Classical BigOperators
variable {J T R K F:Type} [Fintype J] [DecidableEq J] [Fintype T] [CommRing R] [Field K] [Field F]
abbrev Slice (J:Type) [Fintype J] [DecidableEq J] (t:ℕ):={s:Finset J //s.card=t}
def bits {t:ℕ} (s:Slice J t) (i:J):Bool:=decide (i∈s.val)

theorem size (t:ℕ):Fintype.card (Slice J t)=(Fintype.card J).choose t:=by
  have eq:Slice J t≃↥((univ:Finset J).powersetCard t):=
    Equiv.subtypeEquivRight (fun s:Finset J=>by simp)
  rw [Fintype.card_congr eq,Fintype.card_coe,card_powersetCard,card_univ]

def number (δ x y:J→Bool):ℕ:=∏i,((signs δ x y i false).toNat+(signs δ x y i true).toNat)

theorem identity (δ:J→Bool) {t:ℕ} (x y:Slice J t):number δ (bits x) (bits y)=if x=y then 1 else 0:=by
  by_cases eq:x=y
  · subst y;rw [if_pos rfl]
    apply prod_eq_one;intro i _
    cases e:δ i <;> cases z:bits x i <;> simp [signs,e,z]
  · rw [if_neg eq]
    have missing:¬y.val⊆x.val:=fun h=>eq (Subtype.ext (eq_of_subset_of_card_le h (by rw [x.property,y.property])).symm)
    obtain ⟨j,jy,jx⟩:=not_subset.mp missing
    apply prod_eq_zero (mem_univ j)
    have f:bits x j=false:=decide_eq_false jx
    have v:bits y j=true:=decide_eq_true jy
    cases e:δ j <;> simp [signs,e,f,v]

theorem middle (n:ℕ):2^n≤(n+1)*n.choose (n/2):=by
  rw [←Nat.sum_range_choose]
  calc
    _≤∑_i∈range (n+1),n.choose (n/2):=sum_le_sum (fun i _=>Nat.choose_le_middle _ _)
    _=_:=by simp

theorem rank_lower (φ:R→+*K) (ψ:R→+*F) (inj:Function.Injective φ)
    (δ:J→Bool) (t:ℕ) (W:Matrix (J→Bool) (J→Bool) R)
    (promise:∀x y:Slice J t,ψ (W (bits x) (bits y))=(number δ (bits x) (bits y):F)):
    (Fintype.card J).choose t≤(φ.mapMatrix W).rank:=by
  let M:=W.submatrix (bits (J:=J) (t:=t)) (bits (J:=J) (t:=t))
  have eq:ψ.mapMatrix M=1:=by
    ext x y;rw [Matrix.one_apply]
    change ψ (W (bits x) (bits y))=_
    rw [promise,identity];split <;> simp
  have full:=IntegralOutputTransfer.full_rank_of_residue φ ψ inj M 1 eq (by simp)
  have restrict:=GraphTensor.rank_restrict (φ.mapMatrix W) (bits (J:=J) (t:=t)) (bits (J:=J) (t:=t))
  change (φ.mapMatrix M).rank≤_ at restrict
  rw [full,size] at restrict;exact restrict

theorem price (φ:R→+*K) (ψ:R→+*F) (inj:Function.Injective φ) (δ:J→Bool) (t:ℕ)
    (W:Matrix (J→Bool) (J→Bool) R) (terms:T→CutTerm J K)
    (promise:∀x y:Slice J t,ψ (W (bits x) (bits y))=(number δ (bits x) (bits y):F))
    (sum:φ.mapMatrix W=∑j,(terms j).matrix):
    (Fintype.card J).choose t≤∑j,2^(Fintype.card J-(terms j).imbalance):=by
  have h:=rank_lower φ ψ inj δ t W promise
  rw [sum] at h;exact h.trans (separated_rank_sum terms)

theorem uniform (k d m:ℕ) (dle:d≤k) (price:k.choose (k/2)≤m*2^(k-d)):
    2^d≤(k+1)*m:=by
  have low:=(middle k).trans (Nat.mul_le_mul_left _ price)
  have cancel:=Nat.le_of_mul_le_mul_right (c:=2^(k-d)) (a:=2^d) (b:=(k+1)*m) (by
    rw [←pow_add,show d+(k-d)=k by omega,Nat.mul_assoc];exact low) (by positivity)
  exact cancel

#print axioms identity
#print axioms size
#print axioms rank_lower
#print axioms price
#print axioms uniform
end Paper7.DecisionMinor
