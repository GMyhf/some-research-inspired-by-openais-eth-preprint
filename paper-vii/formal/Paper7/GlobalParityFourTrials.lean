import Paper7.GlobalParityDualSampling
import Mathlib.Data.Fintype.BigOperators

/-! Four independent pairs of actual field points and dual masks.
The all-miss sample space is the fourth Cartesian power of the actual
one-trial misses, so no uniqueness promise is used. -/
noncomputable section
namespace Paper7.GlobalParityFourTrials
open Finset GlobalParityCoordinates GlobalParityDualSampling
open scoped Classical BigOperators
variable {K:Type*} [Field K] [Fintype K] [Algebra F K]
local instance :Fintype (Dual K):=GlobalParityDualSampling.dualFinite
abbrev Sample (K:Type*) [Field K] [Algebra F K]:=K×Dual K
def answer {M:ℕ} (S:Finset (Fin M)) (p:Sample K):F:=count_ S (fun i=>p.2 (p.1^i.val))
def yes {M:ℕ} (S:Finset (Fin M)):Finset (Sample K):=univ.filter (fun p=>answer S p=1)
theorem yes_count {M:ℕ} (S:Finset (Fin M)):(yes (K:=K) S).card=hits (K:=K) S:=by
  rw [yes,Finset.card_filter,Fintype.sum_prod_type];apply sum_congr rfl;intro z _
  apply sum_congr rfl;intro b _
  change (if answer S (z,b)=1 then 1 else 0)=(answer S (z,b)).val
  rcases bit (answer S (z,b)) with d|d
  · rw [d,if_neg zero_ne_one];rfl
  · rw [d,if_pos rfl];rfl

def no {M:ℕ} (S:Finset (Fin M)):Finset (Sample K):=(yes S)ᶜ
def fails {M t:ℕ} (S:Finset (Fin M)) (repeat_:Fin t→Sample K):Prop:=∀i,answer S (repeat_ i)=0
theorem all_miss {M:ℕ} (S:Finset (Fin M)) (t:ℕ):
    Fintype.card {f:Fin t→Sample K // fails S f}=(no (K:=K) S).card^t:=by
  let miss:=no (K:=K) S
  have zero (a:Sample K):a∈miss ↔ answer S a=0:=by
    change a∈(yes S)ᶜ ↔ _;rw [mem_compl,yes,mem_filter];simp only [mem_univ,true_and]
    exact ⟨fun h=>(bit _).resolve_right h,fun eq=>eq ▸ zero_ne_one⟩
  let e:{f:Fin t→Sample K // fails S f}≃(Fin t→miss):=
    {toFun:=fun f i=>⟨f.val i,(zero _).mpr (f.property i)⟩
     invFun:=fun g=>⟨fun i=>(g i).val,fun i=>(zero _).mp (g i).property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
theorem four {M:ℕ} {S:Finset (Fin M)} (present:S.Nonempty) (size:2*M≤Fintype.card K):
    2*Fintype.card {f:Fin 4→Sample K // fails S f}<Fintype.card (Fin 4→Sample K):=by
  rw [all_miss,Fintype.card_fun,Fintype.card_fin]
  let Y:=(yes (K:=K) S).card;let N:=(no (K:=K) S).card;let T:=Fintype.card (Sample K)
  have pos_:0<T:=Fintype.card_pos
  have partition:Y+N=T:=Finset.card_add_card_compl _
  have good:T<4*Y:=by rw [show T=Fintype.card K*Fintype.card (Dual K) from Fintype.card_prod ..,show Y=(yes (K:=K) S).card from rfl,yes_count];exact detect present size
  have bound:4*N<3*T:=by omega
  have fourth:=Nat.pow_lt_pow_left bound (by decide:(4:ℕ)≠0)
  rw [mul_pow,mul_pow] at fourth
  change 2*N^4<T^4;norm_num at fourth;omega
omit [Fintype K] in
theorem always_no {M t:ℕ} (repeat_:Fin t→Sample K):fails (∅:Finset (Fin M)) repeat_:=by
  intro i;simp [answer,count_]

#print axioms four
#print axioms always_no
end Paper7.GlobalParityFourTrials
end
