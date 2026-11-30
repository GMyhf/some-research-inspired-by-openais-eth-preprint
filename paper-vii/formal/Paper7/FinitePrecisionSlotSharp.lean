import Paper7.FinitePrecisionSlotInverse

/-! The actual independent-edge state sum, on arbitrary finite edge
alphabets and arbitrary incidence scopes covering the edges. Every
compatible full slot word has coefficient one, before specialization. -/

namespace Paper7.SlotSharp

open Finset MvPolynomial PartialSlots
open scoped BigOperators

variable {J E R:Type} [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E] [CommRing R]
  (A:E→Type) [∀e,Fintype (A e)] [∀e,DecidableEq (A e)] (scope:J→Finset E)

abbrev Color := (e:E)→A e
abbrev Local (j:J) := (e:{e:E // e∈scope j})→A e.val
abbrev Raw:Type := (j:J) × Local A scope j

def read (x:Color A) (j:J) : Local A scope j := fun e=>x e.val

noncomputable def exp (x:Color A) : Raw A scope→₀ℕ :=
  ∑j,Finsupp.single ⟨j,read A scope x j⟩ 1

omit [Fintype E] [DecidableEq E] [∀e,Fintype (A e)] in
theorem exp_apply (x:Color A) (j:J) (v:Local A scope j) :
    exp A scope x ⟨j,v⟩=if read A scope x j=v then 1 else 0 := by
  classical
  simp only [exp,Finsupp.finset_sum_apply,Finsupp.single_apply]
  rw [sum_eq_single j]
  · simp
  · intro k _ hk
    exact if_neg (fun h=>hk (congrArg Sigma.fst h))
  · simp

omit [Fintype E] in
theorem partial_word (x:Color A) : Partial Sigma.fst (exp A scope x) := by
  classical
  intro j
  rw [sum_filter,Fintype.sum_sigma]
  simp only [exp_apply]
  rw [sum_eq_single j]
  · simp
  · intro k _ hk;simp [hk]
  · simp

omit [Fintype E] [DecidableEq E] [∀e,Fintype (A e)] in
theorem words_injective (covered:∀e,∃j,e∈scope j) : Function.Injective (exp A scope) := by
  classical
  intro x y h
  funext e
  obtain ⟨j,he⟩:=covered e
  have ev:=DFunLike.congr_fun h ⟨j,read A scope x j⟩
  rw [exp_apply,exp_apply,if_pos rfl] at ev
  have eq:read A scope y j=read A scope x j := by
    by_contra hn
    rw [if_neg hn] at ev
    contradiction
  exact congrFun eq.symm ⟨e,he⟩

noncomputable def stateSum : MvPolynomial (Raw A scope) R :=
  ∑x:Color A,∏j,X ⟨j,read A scope x j⟩

omit [Fintype E] [DecidableEq E] [∀e,Fintype (A e)] [∀e,DecidableEq (A e)] in
theorem word_term (x:Color A) :
    (∏j,X ⟨j,read A scope x j⟩:MvPolynomial (Raw A scope) R)=monomial (exp A scope x) 1 := by
  classical
  have eq (S:Finset J) : (∏j∈S,X ⟨j,read A scope x j⟩:MvPolynomial (Raw A scope) R)=
      monomial (∑j∈S,Finsupp.single ⟨j,read A scope x j⟩ 1) 1 := by
    induction S using Finset.induction_on with
    | empty=>simp
    | @insert j S hj ih=>
      rw [prod_insert hj,sum_insert hj,ih,show (X ⟨j,read A scope x j⟩:MvPolynomial (Raw A scope) R)=
        monomial (Finsupp.single ⟨j,read A scope x j⟩ 1) 1 from rfl,monomial_mul,one_mul]
  exact eq univ

theorem compatible_coefficient (covered:∀e,∃j,e∈scope j) (x:Color A) :
    coeff (exp A scope x) (stateSum (R:=R) A scope)=1 := by
  classical
  rw [stateSum,coeff_sum]
  simp_rw [word_term,coeff_monomial,(words_injective A scope covered).eq_iff]
  simp

omit [DecidableEq J] [∀e,DecidableEq (A e)] in
theorem scaled_value (π:R) (b:ℕ) (z:Raw A scope→R) :
    eval (fun i=>π^b*z i) (stateSum A scope)=π^(b*Fintype.card J)*eval z (stateSum A scope) := by
  simp only [stateSum,map_sum,map_prod,eval_X,prod_mul_distrib,prod_const,card_univ,←pow_mul,mul_sum]

theorem sharp_state_sum (covered:∀e,∃j,e∈scope j) (x:Color A) (π:R) (b p:ℕ) (low:p≤b*Fintype.card J) :
    Partial Sigma.fst (exp A scope x) ∧ coeff (exp A scope x) (stateSum (R:=R) A scope)=1 ∧
      ∀z:Raw A scope→R,Ideal.Quotient.mk (Ideal.span ({π^p}:Set R))
        (eval (fun i=>π^b*z i) (stateSum A scope))=0 := by
  refine ⟨partial_word A scope x,compatible_coefficient A scope covered x,?_⟩
  intro z
  rw [scaled_value,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (pow_dvd_pow π low) _

#print axioms compatible_coefficient
#print axioms sharp_state_sum

end Paper7.SlotSharp
