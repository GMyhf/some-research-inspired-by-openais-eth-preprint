import Paper7.FeatureProgram

namespace Paper7.FeatureMoments

open scoped BigOperators

variable {B R : Type*} [DecidableEq B] [CommSemiring R]

theorem marginal_affine {J : Type*} [Fintype J] (U : B × Bool → R)
    (Sa Sb C : Finset B) (c : R) (A D : J → R)
    (f g : J → (B → Bool) → R) (hf : ∀ j, Depends Sa (f j)) (hg : ∀ j, Depends Sb (g j)) :
    marginal U (Sa∪Sb) C (fun x => c+(∑ j, A j*f j x)+∑ j, D j*g j x)=
      fun x => tau U ((Sa∪Sb)\C)*c+
        (∑ j, A j*(tau U ((Sa∪Sb)\(C∪Sa))*marginal U Sa (C∩Sa) (f j) x))+
        ∑ j, D j*(tau U ((Sa∪Sb)\(C∪Sb))*marginal U Sb (C∩Sb) (g j) x) := by
  simp only [marginal,sumOut_add,sumOut_constant,sumOut_sum,sumOut_scale]
  funext x
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact congrFun (affine_child U (Sa∪Sb) Sa C Finset.subset_union_left (f j) (hf j)) x
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact congrFun (affine_child U (Sa∪Sb) Sb C Finset.subset_union_right (g j) (hg j)) x

theorem marginal_bilinear {J K : Type*} [Fintype J] [Fintype K]
    (U : B × Bool → R) (Sa Sb C : Finset B) (T : J → K → R)
    (f : J → (B → Bool) → R) (g : K → (B → Bool) → R)
    (hf : ∀ j, Depends Sa (f j)) (hg : ∀ k, Depends Sb (g k)) :
    marginal U (Sa∪Sb) C (fun x => ∑ j, ∑ k, T j k*(f j x*g k x))=
      sumOut U ((Sa∩Sb)\C) (fun x => ∑ j, ∑ k, T j k*
        (marginal U Sa ((C∩Sa)∪(Sa∩Sb)) (f j) x*
          marginal U Sb ((C∩Sb)∪(Sa∩Sb)) (g k) x)) := by
  simp only [marginal,sumOut_sum,sumOut_scale]
  funext x
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact congrFun (conditional_product U Sa Sb C (f j) (g k) (hf j) (hg k)) x

theorem sumOut_singleton (U : B × Bool → R) (i : B) (f : (B → Bool) → R) (x : B → Bool) :
    sumOut U {i} f x=U (i,false)*f (Function.update x i false)+
      U (i,true)*f (Function.update x i true) := by
  have h0 : replace {i} ∅ x=Function.update x i false := by
    funext j
    by_cases h : j=i <;> simp [replace,h,Function.update_apply]
  have h1 : replace {i} {i} x=Function.update x i true := by
    funext j
    by_cases h : j=i <;> simp [replace,h,Function.update_apply]
  have hp : ({i} : Finset B).powerset={∅,{i}} := by
    ext a
    simp only [Finset.mem_powerset,Finset.subset_singleton_iff,Finset.mem_insert,
      Finset.mem_singleton]
  have hn : (∅ : Finset B) ∉ ({ {i} } : Finset (Finset B)) := by
    intro h
    have he := Finset.mem_singleton.mp h
    have hi : i∈(∅ : Finset B) := he.symm ▸ Finset.mem_singleton_self i
    exact Finset.notMem_empty i hi
  rw [sumOut,hp,Finset.sum_insert hn,Finset.sum_singleton]
  simp [weight,h0,h1]

#print axioms marginal_affine
#print axioms marginal_bilinear
#print axioms sumOut_singleton

end Paper7.FeatureMoments
