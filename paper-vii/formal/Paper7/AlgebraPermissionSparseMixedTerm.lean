import Paper7.AlgebraPermissionSparseProductPoly
import Paper7.AlgebraPermissionSparseLeaf

/-! Division of a mixed Newton term on a true product leaf. Either one
coordinate already contains the whole power coefficientwise, or every
coordinate preserves its full center factor and their scalar product
supplies the divisibility measured at the attained center vector. -/
namespace Paper7.SparseMixedTerm
open Finset Polynomial SparseOrdering SparseTensor SparseProductPoly SparseRadix SparseBall SparseLeaf
variable {R I:Type} [CommRing R] [IsDomain R] [Fintype I] [DecidableEq I]

omit [IsDomain R] [DecidableEq I] in
theorem distribute (M c:R) (d:I→R) (H:I→R[X])
    (each:∀i,C (d i)∣H i ∨ C M∣H i) (center:M∣c*∏i,d i):
    ∃v:R,∃G:I→R[X],∀x:I→R,c*(∏i,(H i).eval (x i))=M*(v*∏i,(G i).eval (x i)):=by
  classical
  by_cases all_:∀i,C (d i)∣H i
  · choose g hg using all_
    obtain ⟨v,hv⟩:=center
    refine ⟨v,g,?_⟩
    intro x
    simp only [hg,Polynomial.eval_mul,eval_C,Finset.prod_mul_distrib,←mul_assoc,hv]
  · obtain ⟨j,hj⟩:=not_forall.mp all_
    obtain ⟨U,hU⟩:=(each j).resolve_left hj
    let G (i:I):=if i=j then U else H i
    have h (i:I):H i=C (if i=j then M else 1)*G i:=by
      by_cases e:i=j <;> simp_all [G]
    refine ⟨c,G,?_⟩
    intro x
    have he (i:I):(H i).eval (x i)=(if i=j then M else 1)*(G i).eval (x i):=by rw [h i,Polynomial.eval_mul,eval_C]
    simp only [he]
    rw [Finset.prod_mul_distrib]
    simp;ring

variable {S:I→Type} [∀i,Fintype (S i)] [∀i,Nonempty (S i)] [∀i,DecidableEq (S i)]
  {D:Type} [Fintype D] [DecidableEq D] [Nonempty D] {π:R} (sys:Digits π D)
  (allDiv:∀x y:R,x∣y∨y∣x) (z:∀i,S i→R) (nz:π≠0)
variable {a b n:ℕ} (cap:b≤a) (w:(i:I)→Label sys allDiv (z i) a n)

noncomputable def ctr (i:I):S i:=center sys allDiv (z i) (w i)
noncomputable def chart (i:I):R[X]:=affinity π (z i (ctr sys allDiv z w i)) (w i).val.length

omit [Nonempty D] [Fintype D] [Fintype I] [DecidableEq I] in
theorem in_chart (s:(i:I)→S i) (located:∀i,address sys allDiv (z i) a n (s i)=w i) (i:I):
    (chart sys allDiv z w i).eval (coord sys allDiv (z i) nz a n (s i))=z i (s i):=by
  have h:=recover sys allDiv (z i) nz a n (s i)
  dsimp only at h
  rw [located i] at h
  simp only [chart,affinity,Polynomial.eval_add,Polynomial.eval_mul,eval_C,eval_X,ctr]
  exact h.symm

omit [Fintype D] [Nonempty D] [DecidableEq I] in
include cap in
theorem term_quotient (c:Index I n→R) (k:Index I n) (valid:∀s,π^b∣term allDiv z c k s):
    ∃v:R,∃G:I→R[X],∀s, (∀i,address sys allDiv (z i) a n (s i)=w i)→
      term allDiv z c k s=π^b*(v*∏i,(G i).eval (coord sys allDiv (z i) nz a n (s i))):=by
  let root:=ctr sys allDiv z w
  let H (i:I):=(factor allDiv (z i) (k i).val).comp (chart sys allDiv z w i)
  let d (i:I):=(factor allDiv (z i) (k i).val).eval (z i (root i))
  have each (i:I):C (d i)∣H i ∨ C (π^b)∣H i:=by
    have eq_:=congrArg Subtype.val (centered sys allDiv (z i) (w i))
    change path sys allDiv (z i) a n (root i)=(w i).val at eq_
    simpa only [H,chart,d,root,eq_] using product_content sys allDiv (z i) nz cap (root i) (k i).val (k i).isLt.le
  obtain ⟨v,G,law⟩:=distribute (π^b) (c k) d H each (valid root)
  refine ⟨v,G,?_⟩
  intro s hs
  have h:=law (fun i=>coord sys allDiv (z i) nz a n (s i))
  simpa only [H,eval_comp,in_chart sys allDiv z nz w s hs,term] using h

#print axioms distribute
#print axioms term_quotient
end Paper7.SparseMixedTerm
