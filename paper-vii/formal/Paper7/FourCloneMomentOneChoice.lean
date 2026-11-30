import Paper7.FourCloneMomentScreened

/-! At a singleton tuple the actual affine allocation must choose
exactly one row and exactly the designated target. Its zeroth and
first coefficients therefore decompose over the real target rows. -/
noncomputable section
namespace Paper7.FourCloneMoment.OneChoice
open ModeChoices
open scoped Classical BigOperators
variable {I Z:Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
def one (i:I) (v:Z):I→Option Z:=fun j=>if j=i then some v else none
omit [DecidableEq I] [Fintype Z] in
theorem cell (pick:I→Option Z) (v:Z):
    degreeOf pick v=(Finset.univ.filter (fun j=>pick j=some v)).card:=by
  classical
  rw [degreeOf,Finsupp.finset_sum_apply,Finset.card_filter]
  apply Finset.sum_congr rfl;intro j _
  cases e:pick j with
  | none=>simp [exponent]
  | some w=>by_cases h:w=v <;>simp [exponent,h]
omit [Fintype Z] in
theorem regular (i:I) (v:Z):degreeOf (one i v)=Finsupp.single v 1:=by
  ext w;rw [cell]
  by_cases same:v=w
  · subst w;rw [show Finset.univ.filter (fun j=>one i v j=some v)={i} by ext j;simp [one]];simp
  · have off:∀j,one i v j≠some w:=by intro j;by_cases e:j=i <;>simp [one,e,same]
    simp [off,same]
omit [Fintype Z] in
theorem recovers (v:Z) (pick:I→Option Z) (deg:degreeOf pick=Finsupp.single v 1):
    ∃i,one i v=pick:=by
  classical
  have count:(Finset.univ.filter (fun j=>pick j=some v)).card=1:=by rw [←cell,deg,Finsupp.single_eq_same]
  obtain ⟨i,just⟩:=Finset.card_eq_one.mp count
  have same(j:I):pick j=some v ↔ j=i:=by
    have h:=Finset.ext_iff.mp just j;simpa using h
  refine ⟨i,?_⟩;funext j;by_cases e:j=i
  · rw [one,if_pos e,(same j).mpr e]
  · rw [one,if_neg e];cases val:pick j with
    | none=>rfl
    | some w=>
      have ne:w≠v:=fun eq_=>e ((same j).mp (eq_ ▸ val))
      have zero:(Finset.univ.filter (fun j=>pick j=some w)).card=0:=by
        rw [←cell,deg,Finsupp.single_apply,if_neg (Ne.symm ne)]
      have yes:j∈Finset.univ.filter (fun k=>pick k=some w):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,val⟩
      exact False.elim ((Finset.card_pos.mpr ⟨j,yes⟩).ne' zero)
omit [Fintype I] [Fintype Z] [DecidableEq Z] in
theorem inj (v:Z):Function.Injective (fun i:I=>one i v):=by
  intro i j h;by_contra ne;have at_:=congrFun h i;simp [one,ne] at at_
variable {R:Type} [CommRing R]
omit [Fintype Z] [DecidableEq Z] in
theorem product (v:Z) (value:I→R) (increment:I→Z→R) (i:I):
    (∏j,action (value j) (increment j) (one i v j))=increment i v*∏j∈Finset.univ.erase i,value j:=by
  rw [←Finset.mul_prod_erase Finset.univ (fun j=>action (value j) (increment j) (one i v j)) (Finset.mem_univ i)]
  simp only [one,action];apply congrArg (increment i v*·);apply Finset.prod_congr rfl;intro j h
  exact (if_neg (Finset.mem_erase.mp h).1) ▸ (rfl:action (value j) (increment j) none=value j)
theorem coefficient (v:Z) (value:I→R) (increment:I→Z→R):
    ModeChoices.coefficient (Finsupp.single v 1) value increment=
      ∑i,increment i v*∏j∈Finset.univ.erase i,value j:=by
  classical
  let f:=fun pick:I→Option Z=>if degreeOf pick=Finsupp.single v 1 then ∏j,action (value j) (increment j) (pick j) else 0
  let choices:=Finset.univ.image (fun i:I=>one i v)
  rw [ModeChoices.coefficient]
  trans ∑u,f u
  · apply Finset.sum_congr (by ext;simp);intro u _;rfl
  have filter_:(∑u∈choices,f u)=∑u,f u:=by
    apply Finset.sum_subset (Finset.subset_univ _);intro u _ absent;apply if_neg
    intro good;obtain ⟨i,h⟩:=recovers v u good;exact absent (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  rw [←filter_];unfold choices;rw [Finset.sum_image (fun i _ j _ h=>inj v h)]
  apply Finset.sum_congr rfl;intro i _;dsimp only [f];rw [if_pos (regular i v),product]
end Paper7.FourCloneMoment.OneChoice
#print axioms Paper7.FourCloneMoment.OneChoice.coefficient
