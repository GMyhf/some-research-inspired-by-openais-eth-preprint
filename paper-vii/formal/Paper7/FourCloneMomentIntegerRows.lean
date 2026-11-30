import Paper7.FourCloneMomentSeparatorList
import Paper7.FourCloneMomentBinomial
import Mathlib.Data.Finset.Sort

/-! The inverse row can be executed by signed additions and products
and comparison to the observed baseline times its public diagonal.
The bounds hold for every prefix of the coefficient accumulation. -/
noncomputable section
namespace Paper7.FourCloneMoment.SeparatorList
open Polynomial FinitePrecision
open scoped BigOperators Polynomial
variable {d:ℕ} (coord:Fin d→ℕ)
def diagProduct (i:Fin d):ℤ:=∏j∈Finset.univ.erase i,((coord i:ℤ)-coord j)
theorem diag_value (i:Fin d):diagProduct coord i=(separator coord i).eval (coord i:ℤ):=by simp only [diagProduct,separator,eval_prod,eval_sub,eval_X,eval_C]
def check (base:ℤ) (back data:Fin d→ℤ) (i:Fin d):Bool:=
  decide (applyRow coord i (fun b=>data b-back b)=base*diagProduct coord i)
theorem calculated (unique:Function.Injective coord) (base:ℤ) (positive:base≠0) (back:Fin d→ℤ) (bits:Fin d→Bool):
    check coord base back (raw coord base back (bit ∘ bits))=bits:=by
  funext i;unfold check;rw [equals,diag_value];simp only [raw,add_sub_cancel_left]
  have scale:interpolate coord i (fun b=>base*integerMoments coord (bit ∘ bits) b)=
      base*interpolate coord i (integerMoments coord (bit ∘ bits)):=by
    unfold interpolate;rw [Finset.mul_sum];exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [scale,one];simp only [Function.comp_apply]
  by_cases e:bits i=true
  · simp [e,bit]
  · have z:bits i=false:=by cases h:bits i <;>simp_all
    simp [z,bit,positive,diagonal coord unique i]
theorem key_bound (L:ℕ) (bound:∀j,coord j≤L) (i:Fin d):∀z∈keys coord i,Int.natAbs z≤L:=by
  intro z hz;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz;exact bound j
theorem coefficient_bound (L:ℕ) (bound:∀j,coord j≤L) (i:Fin d) (b:ℕ):
    ((rows (keys coord i))[b]?.getD 0).natAbs≤(L+1)^d:=by
  let cs:=rows (keys coord i)
  have all_:∀c∈cs,Int.natAbs c≤(L+1)^(keys coord i).length:=max_rows _ (key_bound coord L bound i)
  change (cs[b]?.getD 0).natAbs≤_
  by_cases h:b<cs.length
  · rw [List.getElem?_eq_getElem h];apply (all_ _ (List.getElem_mem h)).trans
    rw [keys_size];exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)]
theorem accumulate (L H:ℕ) (bound:∀j,coord j≤L) (i:Fin d) (data:Fin d→ℤ)
    (size:∀b,(data b).natAbs≤H) (initial:Finset (Fin d)):
    (∑b∈initial,(rows (keys coord i))[b.val]?.getD 0*data b).natAbs≤d*((L+1)^d*H):=by
  apply (nat_abs_sum_le ..).trans
  calc _≤∑_b∈initial,((L+1)^d*H):=by
         apply Finset.sum_le_sum;intro b _;rw [Int.natAbs_mul];exact Nat.mul_le_mul (coefficient_bound coord L bound i b.val) (size b)
       _≤_:=by simpa using Nat.mul_le_mul_right ((L+1)^d*H) ((Finset.card_le_univ initial).trans_eq (Fintype.card_fin _))
theorem diagonal_bound (L:ℕ) (bound:∀j,coord j≤L) (i:Fin d):(diagProduct coord i).natAbs≤(L+1)^d:=by
  have scale:(diagProduct coord i).natAbs=∏j∈Finset.univ.erase i,((coord i:ℤ)-coord j).natAbs:=by
    unfold diagProduct;exact map_prod Int.natAbsHom _ _
  rw [scale];apply (Finset.prod_le_prod' (g:=fun _=>L+1) (fun j _=>?_)).trans
  · rw [Finset.prod_const];exact Nat.pow_le_pow_right (by omega) ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  · change ((coord i:ℤ)-coord j).natAbs≤L+1
    have x:=bound i;have y:=bound j
    by_cases bigger:coord j≤coord i
    · rw [←Nat.cast_sub bigger,Int.natAbs_natCast];omega
    · rw [←Int.natAbs_neg,neg_sub,←Nat.cast_sub (Nat.le_of_not_ge bigger),Int.natAbs_natCast];omega
def rowWidth (p L:ℕ):ℕ:=p+(L+1)^2+2*L+5
theorem width_bound (p L:ℕ) (range:d≤L):
    d*((L+1)^d*(2*2^p))<2^(rowWidth p L):=by
  have base:(L+1)^d≤2^((L+1)*d):=by rw [pow_mul];exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  have count:d≤2^d:=Nat.lt_two_pow_self.le
  apply (Nat.mul_le_mul count (Nat.mul_le_mul_right _ base)).trans_lt
  rw [show (2:ℕ)*2^p=2^(p+1) by rw [pow_succ];omega,←pow_add,←pow_add]
  apply Nat.pow_lt_pow_right (by decide:1<2);unfold rowWidth
  have step:=Nat.mul_le_mul_left (L+1) range;nlinarith
theorem row_price (i:Fin d):
    operations (keys coord i)+7*d+3≤15*(d+1)^2:=by
  have paid:=bounded (keys coord i);rw [keys_size] at paid;have n:=i.isLt
  have cancel:d-1+1=d:=by omega
  rw [cancel] at paid;nlinarith
end Paper7.FourCloneMoment.SeparatorList
#print axioms Paper7.FourCloneMoment.SeparatorList.calculated
#print axioms Paper7.FourCloneMoment.SeparatorList.accumulate
#print axioms Paper7.FourCloneMoment.SeparatorList.row_price
