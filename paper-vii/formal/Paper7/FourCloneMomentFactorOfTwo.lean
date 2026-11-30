import Paper7.FourCloneMomentCube

/-! The actual finite target choice sum supplies one factor of two per
occurrence. Its remaining coefficient still depends polynomially only on
doubled unsupported bits. No valuation hypothesis about the child value
is taken as input. -/
noncomputable section
namespace Paper7.FourCloneMoment.Cube
open ModeChoices
open scoped BigOperators
variable {J Z R:Type} [Fintype J] [Fintype Z] [DecidableEq Z] [CommRing R]
def count (β:Z→₀ℕ):=∑v,β v

omit [Fintype Z] [DecidableEq Z] in
theorem action_scale (v:R) (c:Z→R) (u:Option Z):
    action v (fun j=>2*c j) u=2^(u.elim 0 (fun _=>1))*action v c u:=by cases u <;>simp [action]

theorem coefficient_scale (β:Z→₀ℕ) (v:J→R) (c:J→Z→R):
    coefficient β v (fun i j=>2*c i j)=2^(count β)*coefficient β v c:=by
  unfold coefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro pick _
  by_cases ok:degreeOf pick=β
  · have tally:=pick_weight (fun _:Z=>1) pick
    rw [ok] at tally
    simp only [weight,mul_one] at tally
    simp only [if_pos ok,action_scale,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,←tally,count]
  · simp [ok]

variable {I:Type} [Fintype I] [DecidableEq I]
omit [Fintype I] [DecidableEq I] in
theorem regular_coefficient (β:Z→₀ℕ) (v:J→(I→Bool)→R) (c:J→Z→R)
    (regular:∀i,Represented (v i)):
    Represented (fun x=>coefficient β (fun i=>v i x) c):=by
  classical
  unfold coefficient
  apply sum;intro pick
  by_cases ok:degreeOf pick=β
  · simp only [if_pos ok]
    apply product;intro i
    cases h:pick i with
    | none=>exact regular i
    | some j=>exact constant _
  · simp only [if_neg ok];exact constant 0

omit [Fintype I] [DecidableEq I] in
theorem targets (β:Z→₀ℕ) (v:J→(I→Bool)→R) (c:J→Z→R) (reg:∀i,Represented (v i))
    (even:∀i j,(2:R)∣c i j):
    ∃f:(I→Bool)→R,Represented f ∧ ∀x,coefficient β (fun i=>v i x) c=2^(count β)*f x:=by
  choose f use using even
  refine ⟨fun x=>coefficient β (fun i=>v i x) f,regular_coefficient β v f reg,?_⟩
  intro x
  rw [funext (fun i=>funext (use i))]
  exact coefficient_scale β _ f

end Paper7.FourCloneMoment.Cube
#print axioms Paper7.FourCloneMoment.Cube.coefficient_scale
#print axioms Paper7.FourCloneMoment.Cube.targets
