import Paper7.MainLiteralMarks
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Operations

/-! Full marked block degree, product/intersection of the disjoint block
ideals, and actual scalar ray evaluation over any commutative semiring. -/

namespace Paper7.MainMarks
open scoped BigOperators
open MvPolynomial
variable {V A R : Type} [Fintype V] [DecidableEq V] [Fintype A] [CommSemiring R]

theorem support_pattern (tag:A→V→Bool) (w:A→R) {s : V×Bool→₀ℕ} (hs : s∈(formal tag w).support) :
    ∃ b, s=exponent b := by
  classical
  by_contra! h
  exact (MvPolynomial.mem_support_iff.mp hs) (other_coeff _ _ _ h)

theorem block_degree (tag:A→V→Bool) (w:A→R) {s : V×Bool→₀ℕ} (hs : s∈(formal tag w).support) (v : V) :
    s (v,false)+s (v,true)=1 := by
  obtain ⟨b,rfl⟩ := support_pattern _ _ hs
  rw [exponent_at,exponent_at]
  cases b v <;> decide

noncomputable def block (v : V) : Ideal (MvPolynomial (V×Bool) R) :=
  Ideal.span (MvPolynomial.X '' {p : V×Bool | p.1=v})

omit [Fintype V] [DecidableEq V] in
theorem generator (v : V) (b : Bool) : MvPolynomial.X (v,b)∈block (R := R) v :=
  Ideal.subset_span ⟨(v,b),rfl,rfl⟩

omit [DecidableEq V] in
theorem product_mem (tag:A→V→Bool) (w:A→R) :
    formal tag w ∈ ∏v, block (R := R) v := by
  rw [marker_identity]
  apply Ideal.sum_mem
  intro a _
  exact Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod (fun v _ => generator v _))

theorem product_eq_intersection :
    (∏ v : V, block (R := R) v) = ⨅v : V, block (R := R) v := by
  classical
  apply le_antisymm
  · apply le_iInf
    intro v
    exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ v))
  · intro p hp
    have hall (v:V) : p∈block (R := R) v := (iInf_le (fun i => block (R := R) i) v : _≤_) hp
    rw [←p.support_sum_monomial_coeff]
    apply Ideal.sum_mem
    intro s hs
    have choice (v:V) : ∃b:Bool, s (v,b)≠0 := by
      obtain ⟨⟨y,b⟩,hv,hn⟩ := MvPolynomial.mem_ideal_span_X_image.mp (hall v) s hs
      change y=v at hv
      subst y
      exact ⟨b,hn⟩
    choose pick hn using choice
    have hle : exponent pick≤s := by
      intro v
      obtain ⟨v,b⟩ := v
      rw [exponent_at]
      split
      · rename_i hb; subst b; exact Nat.one_le_iff_ne_zero.mpr (hn v)
      · exact Nat.zero_le _
    have qm : (monomial (exponent pick) (1:R)) ∈ ∏ v, block (R := R) v := by
      rw [exponent,monomial_sum_one]
      exact Ideal.prod_mem_prod (fun v _ => generator v _)
    have div : (monomial (exponent pick) (1:R)) ∣ monomial s (coeff s p) :=
      ⟨monomial (s-exponent pick) (coeff s p),by rw [monomial_mul,add_tsub_cancel_of_le hle,one_mul]⟩
    obtain ⟨u,eq⟩ := div
    rw [eq]
    exact Ideal.mul_mem_right _ _ qm

noncomputable def ray (t:R) (b:V→Bool) : (V×Bool)→R := fun p => if p.2=b p.1 then t else 0

omit [DecidableEq V] in
theorem ray_value (tag:A→V→Bool) (w:A→R) (b:V→Bool) (t:R) :
    MvPolynomial.eval (ray t b) (formal tag w) =
      t^Fintype.card V * ∑ a∈Finset.univ.filter (fun a => tag a=b), w a := by
  classical
  have hm (u:V→Bool) : (∏ v, ray t b (v,u v))=if u=b then t^Fintype.card V else 0 := by
    simp only [ray,Fintype.prod_ite_zero,Finset.prod_const,Finset.card_univ,← funext_iff]
  rw [marker_identity,map_sum,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul,map_prod,MvPolynomial.eval_C]
  simp only [MvPolynomial.eval_X,hm]
  split <;> simp [mul_comm]

theorem single_ray (c : (V→Bool)→R) (b:V→Bool) (t:R) :
    MvPolynomial.eval (ray t b) (formal id c)=t^Fintype.card V*c b := by
  classical
  rw [ray_value]
  simp [Finset.sum_filter]

theorem formal_ray (c : (V→Bool)→R) (b:V→Bool) :
    MvPolynomial.eval₂Hom Polynomial.C (ray (Polynomial.X : Polynomial R) b) (formal id c) =
      Polynomial.X^Fintype.card V*Polynomial.C (c b) := by
  change MvPolynomial.eval₂ _ _ _=_
  rw [MvPolynomial.eval₂_eq_eval_map]
  have hm : MvPolynomial.map Polynomial.C (formal id c)=formal id (fun x => Polynomial.C (c x)) := by
    simp only [formal,map_sum,MvPolynomial.map_monomial]
  rw [hm,single_ray]

end Paper7.MainMarks

#print axioms Paper7.MainMarks.block_degree
#print axioms Paper7.MainMarks.product_eq_intersection
#print axioms Paper7.MainMarks.product_mem
#print axioms Paper7.MainMarks.formal_ray
