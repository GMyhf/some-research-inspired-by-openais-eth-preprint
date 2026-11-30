import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Exact counting of the image of a fixed set under a uniform permutation.
The proof constructs transports between all equal-cardinality image fibers. -/

namespace Paper7.DNNF.Permutations

open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def im (p : Equiv.Perm V) (A : Finset V) := A.image p

omit [Fintype V] in
@[simp] theorem im_card (p : Equiv.Perm V) (A : Finset V) : (im p A).card=A.card :=
  Finset.card_image_of_injective _ p.injective

omit [Fintype V] in
theorem im_trans (p t : Equiv.Perm V) (A : Finset V) : im (p.trans t) A=im t (im p A) := by
  simp [im,Finset.image_image,Function.comp_def]

omit [Fintype V] in
@[simp] theorem im_inv (p : Equiv.Perm V) (A : Finset V) : im p.symm (im p A)=A := by
  simp [im,Finset.image_image]

theorem perm_sends {A B : Finset V} (h : A.card=B.card) : ∃ p : Equiv.Perm V, im p A=B := by
  classical
  let inside : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  let outside : {v : V // v∉A} ≃ {v : V // v∉B} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
    simp [h])
  let p := (Equiv.sumCompl (·∈A)).symm.trans ((Equiv.sumCongr inside outside).trans (Equiv.sumCompl (·∈B)))
  refine ⟨p,Finset.eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  simp [p,Equiv.sumCompl_apply_symm_of_pos _ _ hu]

def fiber (A B : Finset V) : Finset (Equiv.Perm V) := Finset.univ.filter fun p => im p A=B

theorem fiber_card (A B : Finset V) (h : A.card=B.card) : (fiber A B).card=(fiber A A).card := by
  classical
  obtain ⟨t,ht⟩ := perm_sends h
  let e : {p : Equiv.Perm V // im p A=A} ≃ {p : Equiv.Perm V // im p A=B} :=
    { toFun := fun p => ⟨p.val.trans t,by rw [im_trans,p.2,ht]⟩
      invFun := fun p => ⟨p.val.trans t.symm,by rw [im_trans,p.2,← ht,im_inv]⟩
      left_inv := fun p => by apply Subtype.ext; ext v; simp
      right_inv := fun p => by apply Subtype.ext; ext v; simp }
  simpa only [Fintype.card_subtype,fiber] using (Fintype.card_congr e).symm

def stays (A U : Finset V) : Finset (Equiv.Perm V) := Finset.univ.filter fun p => im p A ⊆ U

theorem stays_count (A U : Finset V) :
    (stays A U).card = U.card.choose A.card * (fiber A A).card := by
  classical
  calc
    _ = (Finset.univ.filter fun p : Equiv.Perm V => im p A ∈ U.powersetCard A.card).card := by
      simp [stays,Finset.mem_powersetCard]
    _ = ∑ B ∈ U.powersetCard A.card, (fiber A B).card :=
      (Finset.sum_card_fiberwise_eq_card_filter _ _ (fun p => im p A)).symm
    _ = _ := by
      rw [Finset.sum_const_nat (m := (fiber A A).card) (fun B hb => fiber_card A B (Finset.mem_powersetCard.mp hb).2.symm),
        Finset.card_powersetCard]

theorem perm_count (A : Finset V) :
    Fintype.card (Equiv.Perm V)=(Fintype.card V).choose A.card*(fiber A A).card := by
  simpa [stays] using stays_count A Finset.univ

theorem choose_quarters (m : ℕ) : (3*m).choose m*4^m ≤ (4*m).choose m*3^m := by
  have he (i) (hi : i∈Finset.range m) : (3*m-i)*4 ≤ (4*m-i)*3 := by
    have := Finset.mem_range.mp hi
    omega
  have h := Finset.prod_le_prod' he
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,
    ← Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos m)

/-- With four equal quarters, missing one fixed quarter on every source from
another quarter costs a factor no greater than (3/4)^m. Overlap is allowed. -/
theorem misses_quarter {m : ℕ} (hn : Fintype.card V=4*m) (A B : Finset V)
    (ha : A.card=m) (hb : B.card=m) :
    (stays A Bᶜ).card*4^m ≤ Fintype.card (Equiv.Perm V)*3^m := by
  have hbc : Bᶜ.card=3*m := by rw [Finset.card_compl,hn,hb]; omega
  rw [stays_count,perm_count A,ha,hn,hbc]
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (fiber A A).card (choose_quarters m)

end Paper7.DNNF.Permutations

#print axioms Paper7.DNNF.Permutations.stays_count
#print axioms Paper7.DNNF.Permutations.misses_quarter
