import Paper7.NativeMersennePolynomial

/-! An exponent tuple supported on selected modes uses exactly those
columns. Unselected original mode indices need no coefficient test. -/
noncomputable section
namespace Paper7.NativeMersenne
open Finset
open scoped BigOperators
variable {I Z Y R:Type*} [Fintype I] [Fintype Z] [Fintype Y] [DecidableEq I] [DecidableEq Z] [DecidableEq Y] [CommSemiring R]

omit [Fintype Z] [Fintype Y] [DecidableEq I] in
theorem count_embedded (e:Z↪Y) (c:I→Z) (z:Z):countOf (e∘c) (e z)=countOf c z:=by
  apply Fintype.card_congr
  exact (Equiv.refl I).subtypeEquiv (fun i=>e.injective.eq_iff)

omit [Fintype Y] [DecidableEq I] in
theorem no_count (c:I→Y) (y:Y) (no:∀i,c i≠y):countOf c y=0:=by
  apply Fintype.card_eq_zero_iff.mpr;exact ⟨fun i=>no i.val i.property⟩

omit [Fintype Z] [Fintype Y] [DecidableEq I] in
theorem equal_embedded (e:Z↪Y) (c f:I→Z):countOf (e∘c)=countOf (e∘f)↔countOf c=countOf f:=by
  constructor
  · intro eq_;funext z;simpa only [count_embedded] using congrFun eq_ (e z)
  · intro eq_;funext y
    by_cases yes:y∈Set.range e
    · obtain ⟨z,rfl⟩:=yes;simp only [count_embedded,eq_]
    · exact (no_count (e∘c) y (fun i h=>yes ⟨c i,h⟩)).trans (no_count (e∘f) y (fun i h=>yes ⟨f i,h⟩)).symm

theorem selected_rows (e:Z↪Y) (col:I→Z) (A:I→Y→R):
    rowSum (e∘col) A=rowSum col (fun i z=>A i (e z)):=by
  classical
  let lift:(I→Z)→(I→Y):=fun f=>e∘f
  have inject:Function.Injective lift:=fun f g h=>funext fun i=>e.injective (congrFun h i)
  let s:=Finset.univ.image lift
  let term (f:I→Y):R:=if countOf f=countOf (e∘col) then ∏i,A i (f i) else 0
  have small:∑f∈s,term f=∑f:I→Y,term f:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro f _ no
    have neq:countOf f≠countOf (e∘col):=by
      intro eq_;apply no
      have in_ (i:I):∃z,e z=f i:=by
        by_contra! none
        have zero:countOf (e∘col) (f i)=0:=no_count _ _ (fun j=>none (col j))
        have nz:0<countOf f (f i):=Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
        rw [eq_,zero] at nz;omega
      choose g hg using in_
      exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,funext hg⟩
    exact if_neg neq
  change (∑f:I→Y,term f)=_
  rw [←small,show s=Finset.univ.image lift from rfl,Finset.sum_image (fun _ _ _ _ h=>inject h)]
  unfold rowSum;apply Finset.sum_congr rfl;intro f _
  simp only [term,lift,equal_embedded,Function.comp_apply]

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.selected_rows
