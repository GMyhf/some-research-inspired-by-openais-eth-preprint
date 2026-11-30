import Paper7.AlgebraPermissionUniversalExtra

/-! Counting true independent padding spins with one negative
predecessor check and a partial-injective set of second checks. -/
namespace Paper7.PermissionUniversalFiller
open Finset PermissionUniversalExtra PermissionUniversalSoft
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {C T R:Type} [Fintype C] [Fintype T] [CommRing R] (extra:T↪C)
def test (x:Bool):R:=kernel (-1:R) false x

theorem prices:(∑b:Bool,test b)= (3:R) ∧ (∑b:Bool,test b*test b)=(5:R):=by
  simp [test,kernel];constructor <;> ring

theorem sum (x:C→Bool): (∏c,test (R:=R) (x c))*(∏u,test (x (extra u)))=
    ∏c,test (x c)*(if c∈Set.range extra then test (x c) else 1):=by
  rw [prod_mul_distrib];congr 1
  let f (c:C):R:=if c∈Set.range extra then test (x c) else 1
  change _=∏c,f c
  rw [ones extra f (fun c no=>if_neg no)]
  apply prod_congr rfl;intro u _;exact (if_pos (Set.mem_range_self u)).symm

theorem exact_factor:
    (∑x:C→Bool,(∏c,test (R:=R) (x c))*(∏u,test (x (extra u))))=
    (3:R)^(Fintype.card C-Fintype.card T)*5^(Fintype.card T):=by
  let K (c:C) (b:Bool):R:=test b*(if c∈Set.range extra then test b else 1)
  simp_rw [sum extra]
  change (∑x:C→Bool,∏c,K c (x c))=_
  let f (c:C):R:=if c∈Set.range extra then 5 else 3
  calc
    _=∏c,∑b:Bool,K c b:=by
      convert (Fintype.prod_sum K).symm using 1
    _=∏c,f c:=by
      apply prod_congr rfl;intro c _;by_cases h:c∈Set.range extra
      · simp only [K,if_pos h,f];exact prices.2
      · simp only [K,if_neg h,mul_one,f];exact prices.1
    _=_:=by
      rw [←(split extra).prod_comp f,Fintype.prod_sum_type]
      change (∏u:T,f (extra u))*(∏w:Rest extra,f w.val)=_
      have target (u:T):f (extra u)=5:=if_pos (Set.mem_range_self _)
      have rem (w:Rest extra):f w.val=3:=if_neg w.property
      simp only [target,rem,prod_const,card_univ]
      have card:=Fintype.card_congr (split extra);rw [Fintype.card_sum] at card
      rw [show Fintype.card C-Fintype.card T=Fintype.card (Rest extra) by omega,mul_comm]

#print axioms exact_factor
end Paper7.PermissionUniversalFiller
