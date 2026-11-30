import Paper7.GridInterpolation

namespace Paper7.GridInterpolation

open MvPolynomial
open scoped BigOperators Classical

variable {R I : Type*} [CommRing R] [Nontrivial R] [Fintype I] [DecidableEq I] {k : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem node_injective (node : Fin k → R) (h : NativeProbes.Separated node) :
    Function.Injective node := by
  intro i j he
  by_contra hn
  exact (h i j hn).ne_zero (sub_eq_zero.mpr he)

omit [DecidableEq I] in
theorem equal (node : Fin k → R) (h : NativeProbes.Separated node)
    (P Q : MvPolynomial I R) (hp : ∀ i,P.degreeOf i<k) (hq : ∀ i,Q.degreeOf i<k)
    (he : ∀ u : I → Fin k,eval (fun i => node (u i)) P=eval (fun i => node (u i)) Q) : P=Q := by
  let S := Finset.univ.image node
  have hS : S.card=k := by simp [S,Finset.card_image_of_injective _ (node_injective node h)]
  apply RegularGrid.injectivity P Q (fun _ => S)
  · intro i a ha b hb hab
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    exact (h u v (fun huv => hab (congrArg node huv))).isRegular.left
  · intro i
    rw [hS]
    exact (degreeOf_sub_le ..).trans_lt (max_lt (hp i) (hq i))
  · intro x hx
    have hh : ∀ i,∃ j : Fin k,node j=x i := by
      intro i
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hh
    have hx' : x=(fun i => node (u i)) := funext (fun i => (hu i).symm)
    rw [hx']
    exact he u

theorem canonical (node : Fin k → R) (h : NativeProbes.Separated node) (hk : 0<k)
    (P : MvPolynomial I R) :
    ∃! Q : MvPolynomial I R,(∀ i,Q.degreeOf i<k) ∧
      ∀ u : I → Fin k,eval (fun i => node (u i)) Q=eval (fun i => node (u i)) P := by
  have hd : ∀ i,(remainder node P).degreeOf i<k := fun i =>
    (degree node _ i).trans_lt (by omega)
  have hv : ∀ u : I → Fin k,eval (fun i => node (u i)) (remainder node P)=
      eval (fun i => node (u i)) P := value node h _
  refine ⟨remainder node P,⟨hd,hv⟩,?_⟩
  intro Q hQ
  exact equal node h Q _ hQ.1 hd (fun u => (hQ.2 u).trans (hv u).symm)

theorem fixed (node : Fin k → R) (h : NativeProbes.Separated node) (hk : 0<k)
    (P : MvPolynomial I R) (hp : ∀ i,P.degreeOf i<k) : remainder node P=P := by
  exact equal node h _ P (fun i => (degree node _ i).trans_lt (by omega)) hp (value node h _)

#print axioms node_injective
#print axioms equal
#print axioms canonical
#print axioms fixed

end Paper7.GridInterpolation
