import Paper7.FeatureContexts
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto

/-! Exact weighted marginalization of overlapping Boolean supports. A true
assignment is represented by a subset, and every local assignment is counted
once. All identities hold in an arbitrary commutative semiring. -/

namespace Paper7.FeatureMoments

open scoped BigOperators

variable {B R : Type*} [DecidableEq B] [CommSemiring R]

theorem sum_powerset_union (S T : Finset B) (hST : Disjoint S T) (f : Finset B → R) :
    (∑ a ∈ S.powerset, ∑ b ∈ T.powerset, f (a ∪ b))=
      ∑ c ∈ (S ∪ T).powerset, f c := by
  rw [← Finset.sum_product S.powerset T.powerset (fun ab => f (ab.1 ∪ ab.2))]
  have hd : ∀ i, i∈S → i∈T → False := fun i hi hj => Finset.disjoint_left.mp hST hi hj
  refine Finset.sum_bij' (fun ab _ => ab.1 ∪ ab.2)
    (fun c _ => (c ∩ S,c ∩ T)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ hab
    simp only [Finset.mem_product,Finset.mem_powerset] at hab ⊢
    exact Finset.union_subset_union hab.1 hab.2
  · intro c _
    simp only [Finset.mem_product,Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right,Finset.inter_subset_right⟩
  · rintro ⟨a,b⟩ hab
    simp only [Finset.mem_product,Finset.mem_powerset] at hab
    apply Prod.ext
    · ext i
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨hi,his⟩
        rcases hi with hi | hi
        · exact hi
        · exact False.elim (hd i his (hab.2 hi))
      · intro hi; exact ⟨Or.inl hi,hab.1 hi⟩
    · ext i
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨hi,hit⟩
        rcases hi with hi | hi
        · exact False.elim (hd i (hab.1 hi) hit)
        · exact hi
      · intro hi; exact ⟨Or.inr hi,hab.2 hi⟩
  · intro c hc
    simp only [Finset.mem_powerset] at hc
    ext i
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · tauto
    · intro hi
      have hh := hc hi
      simp only [Finset.mem_union] at hh
      tauto

def replace (S a : Finset B) (x : B → Bool) : B → Bool :=
  fun i => if i∈S then decide (i∈a) else x i

def weight (U : B × Bool → R) (S a : Finset B) : R :=
  ∏ i ∈ S, U (i,decide (i∈a))

def sumOut (U : B × Bool → R) (S : Finset B) (f : (B → Bool) → R) : (B → Bool) → R :=
  fun x => ∑ a ∈ S.powerset, weight U S a * f (replace S a x)

def Depends (S : Finset B) (f : (B → Bool) → R) : Prop :=
  ∀ x y, (∀ i∈S, x i=y i) → f x=f y

theorem replace_union (S T a b : Finset B) (hST : Disjoint S T)
    (ha : a⊆S) (hb : b⊆T) (x : B → Bool) :
    replace T b (replace S a x)=replace (S∪T) (a∪b) x := by
  funext i
  have hd : ¬ (i∈S ∧ i∈T) := fun h => Finset.disjoint_left.mp hST h.1 h.2
  have ha' : i∈a → i∈S := fun h => ha h
  have hb' : i∈b → i∈T := fun h => hb h
  simp only [replace,Finset.mem_union]
  by_cases hiS : i∈S <;> by_cases hiT : i∈T <;>
    simp_all

theorem weight_union (U : B × Bool → R) (S T a b : Finset B) (hST : Disjoint S T)
    (ha : a⊆S) (hb : b⊆T) :
    weight U (S∪T) (a∪b)=weight U S a*weight U T b := by
  unfold weight
  rw [Finset.prod_union hST]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have hni : i∉b := fun h => Finset.disjoint_left.mp hST hi (hb h)
    simp [hni]
  · apply Finset.prod_congr rfl
    intro i hi
    have hni : i∉a := fun h => Finset.disjoint_left.mp hST (ha h) hi
    simp [hni]

theorem sumOut_union (U : B × Bool → R) (S T : Finset B) (hST : Disjoint S T)
    (f : (B → Bool) → R) : sumOut U (S∪T) f=sumOut U S (sumOut U T f) := by
  funext x
  unfold sumOut
  rw [← sum_powerset_union S T hST]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [weight_union U S T a b hST (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb),
    replace_union S T a b hST (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb),mul_assoc]

theorem sumOut_empty (U : B × Bool → R) (f : (B → Bool) → R) : sumOut U ∅ f=f := by
  funext x
  simp only [sumOut,Finset.powerset_empty,Finset.sum_singleton,weight,Finset.prod_empty,one_mul]
  have he : replace ∅ ∅ x=x := by funext i; simp [replace]
  rw [he]

theorem sumOut_add (U : B × Bool → R) (S : Finset B) (f g : (B → Bool) → R) :
    sumOut U S (fun x => f x+g x)=fun x => sumOut U S f x+sumOut U S g x := by
  funext x
  simp [sumOut,mul_add,Finset.sum_add_distrib]

theorem sumOut_scale (U : B × Bool → R) (S : Finset B) (f : (B → Bool) → R) (c : R) :
    sumOut U S (fun x => c*f x)=fun x => c*sumOut U S f x := by
  funext x
  simp only [sumOut,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ac_rfl

theorem sumOut_sum {J : Type*} [Fintype J] (U : B × Bool → R) (S : Finset B)
    (f : J → (B → Bool) → R) :
    sumOut U S (fun x => ∑ j, f j x)=fun x => ∑ j, sumOut U S (f j) x := by
  funext x
  simp only [sumOut,Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_weights (U : B × Bool → R) (S : Finset B) :
    (∑ a ∈ S.powerset, weight U S a)=∏ i∈S, (U (i,true)+U (i,false)) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro a ha
  have has := Finset.mem_powerset.mp ha
  unfold weight
  rw [← Finset.prod_sdiff has,mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [hi]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.mem_sdiff.mp hi |>.2]

def tau (U : B × Bool → R) (S : Finset B) : R :=
  ∏ i∈S, (U (i,true)+U (i,false))

theorem sumOut_constant (U : B × Bool → R) (S : Finset B) (c : R) :
    sumOut U S (fun _ => c)=fun _ => tau U S*c := by
  funext x
  rw [sumOut,← Finset.sum_mul,sum_weights]
  rfl

theorem replace_preserves (S T : Finset B) (hST : Disjoint S T)
    (a : Finset B) (x : B → Bool) {i : B} (hi : i∈T) : replace S a x i=x i := by
  have hn : i∉S := fun h => Finset.disjoint_left.mp hST h hi
  simp [replace,hn]

theorem sumOut_mul_of_independent (U : B × Bool → R) (S T : Finset B)
    (hST : Disjoint S T) (f g : (B → Bool) → R) (hg : Depends T g) :
    sumOut U S (fun x => f x*g x)=fun x => sumOut U S f x*g x := by
  funext x
  simp only [sumOut,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [hg (replace S a x) x (fun i hi => replace_preserves S T hST a x hi),mul_assoc]

theorem sumOut_independent (U : B × Bool → R) (S T : Finset B)
    (hST : Disjoint S T) (f : (B → Bool) → R) (hf : Depends T f) :
    sumOut U S f=fun x => tau U S*f x := by
  have h := sumOut_mul_of_independent U S T hST (fun _ => 1) f hf
  simpa only [one_mul,sumOut_constant,mul_one] using h

theorem sumOut_depends (U : B × Bool → R) (S T : Finset B)
    (f : (B → Bool) → R) (hf : Depends T f) : Depends (T\S) (sumOut U S f) := by
  intro x y hxy
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply hf
  intro i hi
  by_cases his : i∈S
  · simp [replace,his]
  · simpa [replace,his] using hxy i (Finset.mem_sdiff.mpr ⟨hi,his⟩)

omit [DecidableEq B] [CommSemiring R] in
theorem Depends.mono {S T : Finset B} {f : (B → Bool) → R}
    (hf : Depends S f) (hST : S⊆T) : Depends T f :=
  fun x y h => hf x y (fun i hi => h i (hST hi))

def marginal (U : B × Bool → R) (S C : Finset B) (f : (B → Bool) → R) :=
  sumOut U (S\C) f

theorem marginal_depends (U : B × Bool → R) (S C : Finset B)
    (f : (B → Bool) → R) (hf : Depends S f) : Depends C (marginal U S C f) := by
  have h := sumOut_depends U (S\C) S f hf
  apply h.mono
  intro i hi
  simp only [Finset.mem_sdiff] at hi
  tauto

/-- Extra context required by another parent is marginalized on the edge;
it is neither duplicated nor discarded. -/
theorem marginal_nested (U : B × Bool → R) (S C I : Finset B)
    (hCS : C⊆S) (hIC : I⊆C) (f : (B → Bool) → R) :
    sumOut U (C\I) (marginal U S C f)=marginal U S I f := by
  have hd : Disjoint (C\I) (S\C) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1
  have he : (C\I) ∪ (S\C)=S\I := by
    ext i
    have hc : i∈C → i∈S := fun h => hCS h
    have hi : i∈I → i∈C := fun h => hIC h
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  rw [marginal,← sumOut_union U _ _ hd,he]
  rfl

theorem affine_child (U : B × Bool → R) (V S C : Finset B) (hSV : S⊆V)
    (f : (B → Bool) → R) (hf : Depends S f) :
    marginal U V C f=fun x => tau U (V\(C∪S))*marginal U S (C∩S) f x := by
  have hd : Disjoint (V\(C∪S)) (S\C) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hj).1))
  have he : (V\(C∪S)) ∪ (S\C)=V\C := by
    ext i
    have hs : i∈S → i∈V := fun h => hSV h
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hx : S\(C∩S)=S\C := by ext i; simp only [Finset.mem_sdiff,Finset.mem_inter]; tauto
  have hs : Disjoint (V\(C∪S)) S := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union.mpr (Or.inr hj))
  have hf' := (sumOut_depends U (S\C) S f hf).mono Finset.sdiff_subset
  unfold marginal
  rw [hx,← he,sumOut_union U _ _ hd,sumOut_independent U _ S hs _ hf']

theorem sumOut_mul_of_left_independent (U : B × Bool → R) (S T : Finset B)
    (hST : Disjoint S T) (f g : (B → Bool) → R) (hf : Depends T f) :
    sumOut U S (fun x => f x*g x)=fun x => f x*sumOut U S g x := by
  simpa only [mul_comm] using sumOut_mul_of_independent U S T hST g f hf

theorem private_product (U : B × Bool → R) (Sa Sb A B' : Finset B)
    (hAB : Disjoint A B') (hAS : Disjoint A Sb) (hBS : Disjoint B' Sa)
    (f g : (B → Bool) → R) (hf : Depends Sa f) (hg : Depends Sb g) :
    sumOut U (A∪B') (fun x => f x*g x)=
      fun x => sumOut U A f x*sumOut U B' g x := by
  rw [sumOut_union U A B' hAB,sumOut_mul_of_left_independent U B' Sa hBS f g hf]
  apply sumOut_mul_of_independent U A Sb hAS
  exact (sumOut_depends U B' Sb g hg).mono Finset.sdiff_subset

/-- Both child moments are conditioned on the true overlap. The shared
marks occur once, outside their product. This remains correct when the two
references name the same previously computed register. -/
theorem conditional_product (U : B × Bool → R) (Sa Sb C : Finset B)
    (f g : (B → Bool) → R) (hf : Depends Sa f) (hg : Depends Sb g) :
    marginal U (Sa∪Sb) C (fun x => f x*g x)=
      sumOut U ((Sa∩Sb)\C) (fun x =>
        marginal U Sa ((C∩Sa)∪(Sa∩Sb)) f x*
        marginal U Sb ((C∩Sb)∪(Sa∩Sb)) g x) := by
  let A := Sa\(C∪Sb)
  let B' := Sb\(C∪Sa)
  let O := (Sa∩Sb)\C
  have ha : Sa\((C∩Sa)∪(Sa∩Sb))=A := by
    ext i; simp only [A,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]; tauto
  have hb : Sb\((C∩Sb)∪(Sa∩Sb))=B' := by
    ext i; simp only [B',Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]; tauto
  have hAB : Disjoint A B' := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [A,B',Finset.mem_sdiff,Finset.mem_union] at hi hj
    tauto
  have hAS : Disjoint A Sb := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [A,Finset.mem_sdiff,Finset.mem_union] at hi
    tauto
  have hBS : Disjoint B' Sa := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [B',Finset.mem_sdiff,Finset.mem_union] at hi
    tauto
  have hO : Disjoint O (A∪B') := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [A,B',O,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter] at hi hj
    tauto
  have hU : O∪(A∪B')=(Sa∪Sb)\C := by
    ext i
    simp only [A,B',O,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
    tauto
  unfold marginal
  rw [ha,hb,← hU,sumOut_union U O (A∪B') hO,
    private_product U Sa Sb A B' hAB hAS hBS f g hf hg]

#print axioms marginal_nested
#print axioms affine_child
#print axioms conditional_product

#print axioms sum_powerset_union
#print axioms sumOut_union
#print axioms sumOut_mul_of_independent
#print axioms sumOut_depends

end Paper7.FeatureMoments
