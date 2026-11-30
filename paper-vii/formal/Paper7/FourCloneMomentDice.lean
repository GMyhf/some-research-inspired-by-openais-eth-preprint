import Paper7.FourCloneMomentSymbols
import Paper7.MainLayoutAverage
import Mathlib.Data.Fin.SuccPred

/-! A finite equally-likely random code for the exact biased pair
law. The private two flags out of 64 create the equality atom.
Using the hole-skipping bijection gives every unequal target exactly
one of the other 63 outcomes. -/
namespace Paper7.FourCloneMoment.Dice
open Symbols MainAverage
open scoped BigOperators
abbrev Offset:=Fin 63
def other (a:S) (d:Offset):S:=a.succAbove d
def row (a:S) (d:Offset):S:=other a d
def clone (s:S) (pick:S) (e:Offset):S:=if pick.val<2 then s else other s e
theorem forbidden (a:S) (d:Offset):row a d≠a:=Fin.succAbove_ne a d
theorem offset (a j:S):mean (fun d:Offset=>indicator (other a d=j))=rowLaw a j:=by
  by_cases eq_:j=a
  · subst j;simp [mean,indicator,other,Fin.succAbove_ne,rowLaw,sameElse]
  · obtain ⟨d,hit⟩:=Fin.exists_succAbove_eq eq_
    have one(x:Offset):other a x=j ↔ x=d:=by rw [←hit];exact Fin.succAbove_right_injective.eq_iff
    simp only [mean,indicator,one,Finset.sum_ite_eq',Finset.mem_univ,if_true,Fintype.card_fin,rowLaw,sameElse,if_neg eq_];norm_num
theorem product_mean {X Y:Type} [Fintype X] [Fintype Y] (f:X→Y→ℚ):
    mean (fun z:X×Y=>f z.1 z.2)=mean (fun x:X=>mean (f x)):=by
  unfold mean;rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div];ring
theorem clone_law (s j:S):mean (fun z:S×Offset=>indicator (clone s z.1 z.2=j))=cloneLaw s j:=by
  classical
  rw [product_mean (fun z e=>indicator (clone s z e=j))]
  have point(z:S):mean (fun e:Offset=>indicator (clone s z e=j))=if z.val<2 then indicator (s=j) else rowLaw s j:=by
    by_cases h:z.val<2
    · simp [clone,h,mean_const]
    · simp only [clone,h,if_false];exact offset s j
  simp_rw [point]
  have total (A B:ℚ):(∑i:S,if i.val<2 then A else B)=2*A+62*B:=by
    have split (i:S):(if i.val<2 then A else B)=(if i=0 then A-B else 0)+(if i=1 then A-B else 0)+B:=by
      by_cases zero:i=0
      · subst i;norm_num
      by_cases one:i=1
      · subst i;norm_num
      · have no:¬i.val<2:=by
          have iz:i.val≠0:=fun e=>zero (Fin.ext e)
          have io:i.val≠1:=fun e=>one (Fin.ext e)
          omega
        simp [zero,one,no]
    simp only [split,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  unfold mean;rw [total];by_cases eq_:s=j
  · subst j;norm_num [indicator,rowLaw,cloneLaw,sameElse]
  · norm_num [indicator,rowLaw,cloneLaw,sameElse,eq_,Ne.symm eq_]
end Paper7.FourCloneMoment.Dice
#print axioms Paper7.FourCloneMoment.Dice.offset
#print axioms Paper7.FourCloneMoment.Dice.clone_law
