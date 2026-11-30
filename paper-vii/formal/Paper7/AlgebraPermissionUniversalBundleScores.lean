import Paper7.AlgebraPermissionUniversalBundleLabels

/-! Candidate comparisons on the true degree-four local tests reduce
to comparing nonnegative integers with a single public denominator. -/
namespace Paper7.PermissionUniversalBundleScores
open MainLayout MainAverage MainConditional PermissionUniversalBundleLabels
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {I V B T A:Type} [Fintype I] [Fintype T] [Fintype A]
  [DecidableEq V] [DecidableEq B] [DecidableEq T] [DecidableEq A] [Inhabited A]
variable (v:I→V) (b:I→B)
local notation "W" => T→A
local notation "J" => Keys V B
noncomputable def costOf (e:I×I) (p:State J W):ℕ:=
  let term:=test v b e
  hits term p*(Fintype.card W)^(4-term.scope.card)
noncomputable def score (p:State J W):ℕ:=∑e:I×I,costOf v b e p

omit [Fintype I] [Fintype A] [DecidableEq T] [Inhabited A] in
theorem arity (e:I×I):((test (T:=T) (A:=A) v b e).scope).card≤4:=by
  rcases e with ⟨i,j⟩
  change (insert (Sum.inl (v i)) (insert (Sum.inl (v j)) {Sum.inr (b i),Sum.inr (b j)}):Finset J).card≤4
  grw [Finset.card_insert_le,Finset.card_insert_le,Finset.card_le_two]

omit [Fintype I] in
theorem local_score (e:I×I) (p:State J W):
    (test v b e).conditional p=(costOf v b e p:ℚ)/(Fintype.card W:ℚ)^4 ∧
    costOf v b e p≤(Fintype.card W)^4:=by
  let term:Term J W:=test v b e
  have h:term.scope.card≤4:=arity v b e
  have ext_:term.scope.card+(4-term.scope.card)=4:=by omega
  have powers:(Fintype.card W)^term.scope.card*(Fintype.card W)^(4-term.scope.card)=(Fintype.card W)^4:=by rw [←pow_add,ext_]
  have eq:=term_fraction term p 1 (by
    intro x;dsimp only [term,test,incidenceTest,div_one,Nat.cast_one];unfold indicator;split_ifs <;> norm_num at *)
  have nz:(Fintype.card W:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  constructor
  · rw [eq,Nat.cast_one,mul_one];unfold costOf
    push_cast
    change (hits term p:ℚ)/(Fintype.card W:ℚ)^term.scope.card=
      (hits term p:ℚ)*(Fintype.card W:ℚ)^(4-term.scope.card)/(Fintype.card W:ℚ)^4
    have fp:(Fintype.card W:ℚ)^term.scope.card*(Fintype.card W:ℚ)^(4-term.scope.card)=(Fintype.card W:ℚ)^4:=by rw [←pow_add,ext_]
    rw [←fp];field_simp
  · exact (Nat.mul_le_mul_right _ (hits_bound term p)).trans_eq powers

theorem complete (p:State J W):
    cost (test v b) p=(score v b p:ℚ)/(Fintype.card W:ℚ)^4 ∧
    score v b p≤(Fintype.card I)^2*(Fintype.card W)^4:=by
  constructor
  · unfold cost score;push_cast;rw [Finset.sum_div];apply Finset.sum_congr rfl;intro e _;exact (local_score v b e p).1
  · calc _≤∑_e:I×I,(Fintype.card W)^4:=Finset.sum_le_sum (fun e _=>(local_score v b e p).2)
         _=_:=by simp [Fintype.card_prod,pow_two]

#print axioms local_score
#print axioms complete
end Paper7.PermissionUniversalBundleScores
