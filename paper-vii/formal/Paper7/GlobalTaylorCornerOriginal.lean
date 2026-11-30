import Paper7.GlobalTaylorScaleCircuit
import Paper7.GlobalTaylorCornerCNF
import Paper7.GlobalEdgeTensor

/-! The independent-edge state sum, the hard-pinned ordinary CNF and the
explicit scale-dependent rational circuit give precisely the same integer
answer on each tested sparse corner. -/
noncomputable section
namespace Paper7.GlobalTaylor.ScaleCircuit
open FiniteArithmetic GlobalEdge MvPolynomial Finset
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] {m w:ℕ}
variable (p:Fin m→Bool→V)

theorem state_corner (h:ℕ) (a:Tuples p (2^w)) (live:V→Bool):
    eval (atCorner p h a live) (stateSum p (2^w))=
      if compatible p (2^w) a ∧ (∀v,live v=true) then (2:ℚ)^(h*Fintype.card V) else 0:=by
  letI : DecidableEq (Fin m):=fun a b=>Classical.propDecidable (a=b)
  rw [stateSum_value]
  let row (σ:Global (E:=Fin m) (2^w)):=locals p (2^w) (diagonal (2^w) σ)
  have each (σ:Global (E:=Fin m) (2^w)):(∏v,atCorner p h a live ⟨v,row σ v⟩)=
      if row σ=a ∧ (∀v,live v=true) then 2^(h*Fintype.card V) else 0:=by
    by_cases ok:row σ=a ∧ ∀v,live v=true
    · rw [if_pos ok];simp only [atCorner,ok.1,ok.2,and_self,if_true,prod_const,card_univ,←pow_mul]
    · rw [if_neg ok]
      have missing:∃v,¬(row σ v=a v ∧ live v=true):=by
        by_contra! no;exact ok ⟨funext (fun v=>(no v).1),fun v=>(no v).2⟩
      obtain ⟨v,no⟩:=missing;exact prod_eq_zero (mem_univ v) (if_neg no)
  change (∑σ,∏v,atCorner p h a live ⟨v,row σ v⟩)=_;simp_rw [each]
  by_cases good:compatible p (2^w) a ∧ ∀v,live v=true
  · let s:Global (E:=Fin m) (2^w):=fun e=>flatten p (2^w) a e false
    have same:row s=a:=by
      dsimp [row,s];rw [(consistent_iff _ _).mp good.1,local_flatten]
    rw [if_pos good,sum_eq_single s,if_pos ⟨same,good.2⟩]
    · intro σ _ ne_;apply if_neg;intro y;apply ne_;apply diagonal_injective (2^w);apply local_injective p (2^w);exact y.1.trans same.symm
    · simp
  · rw [if_neg good];apply sum_eq_zero;intro σ _;apply if_neg;rintro ⟨eq_,live_⟩;apply good
    refine ⟨?_,live_⟩;rw [←eq_];exact consistent_diagonal (2^w) σ

theorem original_corner (h:ℕ) (a:Tuples p (2^w)) (live:V→Bool):
    let P:=stateSum (R:=ℚ) p (2^w);let x:=atCorner p h a live
    let f:=CornerCNF.file (h*Fintype.card V) (flatten p (2^w) a) live
    evaluate (whole p h).compile x ()=eval x P ∧ (Fintype.card {z // DefinitionalCNF.Holds f z}:ℚ)=eval x P:=by
  dsimp only;rw [whole_value,state_corner,CornerCNF.ordinary_count];refine ⟨rfl,?_⟩
  change (↑(if compatible p (2^w) a ∧ ∀v,live v=true then 2^(h*Fintype.card V) else 0:ℕ):ℚ)=_
  split_ifs <;>norm_cast

end Paper7.GlobalTaylor.ScaleCircuit
#print axioms Paper7.GlobalTaylor.ScaleCircuit.original_corner
