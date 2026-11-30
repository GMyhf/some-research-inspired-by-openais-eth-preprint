import Paper7.VerifierSoft

namespace Paper7.InjectionPins

open VerifierSoft
open scoped BigOperators Classical

variable {I J R : Type} [Fintype I] [Fintype J] [CommRing R]

noncomputable def extend (e : I → J) (x : I → Bool) : J → Bool :=
  fun j => if h : ∃ i,e i=j then x h.choose else false

def Allowed (e : I → J) (z : J → Bool) : Prop :=
  ∀ j,(¬ ∃ i,e i=j) → z j=false

omit [Fintype J] in
theorem extend_at (e : I → J) (he : Function.Injective e) (x : I → Bool) (i : I) :
    extend e x (e i)=x i := by
  have hi : ∃ j,e j=e i := ⟨i,rfl⟩
  simp only [extend,dif_pos hi]
  rw [he hi.choose_spec]

omit [Fintype J] in
theorem extend_allowed (e : I → J) (x : I → Bool) : Allowed e (extend e x) := by
  intro j hj
  simp [extend,hj]

noncomputable def assignmentEquiv (e : I → J) (he : Function.Injective e) :
    {z : J → Bool // Allowed e z} ≃ (I → Bool) where
  toFun z := z.val ∘ e
  invFun x := ⟨extend e x,extend_allowed e x⟩
  left_inv z := by
    apply Subtype.ext
    funext j
    by_cases h : ∃ i,e i=j
    · obtain ⟨i,rfl⟩ := h
      exact extend_at e he _ i
    · simp only [extend,dif_neg h]
      exact (z.property j h).symm
  right_inv x := by funext i; exact extend_at e he x i

noncomputable def weights (e : I → J) (U : I → Bool → R) (j : J) (b : Bool) : R :=
  if h : ∃ i,e i=j then U h.choose b else if b then 0 else 1

omit [Fintype J] in
theorem weight_at (e : I → J) (he : Function.Injective e) (U : I → Bool → R) (i : I) (b : Bool) :
    weights e U (e i) b=U i b := by
  have hi : ∃ j,e j=e i := ⟨i,rfl⟩
  simp only [weights,dif_pos hi]
  rw [he hi.choose_spec]

theorem product (e : I → J) (he : Function.Injective e) (U : I → Bool → R) (z : J → Bool) :
    (∏ j,weights e U j (z j))=if Allowed e z then ∏ i,U i (z (e i)) else 0 := by
  by_cases h : Allowed e z
  · rw [if_pos h]
    let M := Finset.univ.image e
    have hm : (∏ j∈M,weights e U j (z j))=∏ j,weights e U j (z j) := by
      apply Finset.prod_subset (Finset.subset_univ M)
      intro j _ hj
      have hn : ¬∃ i,e i=j := by simpa [M] using hj
      simp [weights,hn,h j hn]
    rw [← hm]
    change (∏ j∈Finset.univ.image e,weights e U j (z j))=_
    rw [Finset.prod_image (fun _ _ _ _ hh => he hh)]
    exact Finset.prod_congr rfl (fun i _ => weight_at e he U i (z (e i)))
  · rw [if_neg h]
    obtain ⟨j,hj,hz⟩ : ∃ j,(¬∃ i,e i=j) ∧ z j≠false := by simpa [Allowed] using h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have ht : z j=true := by cases hz' : z j <;> simp_all
    simp [weights,hj,ht]

theorem count (e : I → J) (he : Function.Injective e) (f : (J → Bool) → Bool) (U : I → Bool → R) :
    VerifierSoft.count f (weights e U)=VerifierSoft.count (fun x => f (extend e x)) U := by
  unfold VerifierSoft.count
  simp_rw [product e he U]
  have ht (z : J → Bool) :
      (if f z then (if Allowed e z then ∏ i,U i (z (e i)) else 0) else 0)=
      if Allowed e z then (if f z then ∏ i,U i (z (e i)) else 0) else 0 := by
    by_cases h : Allowed e z <;> cases f z <;> simp [h]
  simp_rw [ht]
  rw [← Finset.sum_filter]
  calc
    _=∑ z : {z : J → Bool // Allowed e z},if f z.val then ∏ i,U i (z.val (e i)) else 0 :=
      Finset.sum_subtype _ (by simp) _
    _=_ := by
      symm
      have hh := Equiv.sum_comp (assignmentEquiv e he).symm
        (fun z : {z : J → Bool // Allowed e z} => if f z.val then ∏ i,U i (z.val (e i)) else 0)
      have hx (x : I → Bool) : ((assignmentEquiv e he).symm x).val=extend e x := rfl
      simpa only [hx,extend_at e he] using hh

#print axioms assignmentEquiv
#print axioms product
#print axioms count

end Paper7.InjectionPins
