import Paper7.AlgebraPermissionSparseProductAtlas
import Paper7.AlgebraPermissionSparseSimplex

/-! Common row features for every sparse product receiver. Each coordinate
uses the true set in its own current leaf; all columns share the same leaf
labels and the same slack-padded terminal simplex. -/
namespace Paper7.SparseProductFeatures
open Finset SparseRadix SparseAtlas SparseSchedule SparseProductAtlas SparseProductPoly SparseSimplex SparseOrdering
variable {R I J D:Type} [CommRing R] [IsDomain R] [Fintype I] [DecidableEq I] {S:I→Type}
  [∀i,Fintype (S i)] [∀i,Nonempty (S i)] [∀i,DecidableEq (S i)]
  [Fintype D] [DecidableEq D] [Nonempty D] {π:R} (sys:Digits π D)
  (allDiv:∀x y:R,x∣y∨y∣x) (nz:π≠0) (A:(i:I)→Atlas R (S i))
abbrev Amount (h q p:ℕ) (L:List ℕ):=q^h*(h+p-1).choose h*(bound q (p+L.sum) L)^h
abbrev Key (q p:ℕ):=Cells A×Active I (q*p) q p
noncomputable def row (q p:ℕ) (s:(i:I)→S i) (m:Key A q p):R:=
  if (fun i=>(A i).loc (s i))=m.1 then
    ∏i,(factor allDiv (parameter (A i) (m.1 i)) (m.2.val i).val).eval ((A i).param (s i)) else 0

omit [IsDomain R] [CommRing R] [∀i,Fintype (S i)] [∀i,Nonempty (S i)] [∀i,DecidableEq (S i)] in
theorem size {p q:ℕ} (hp:0<p) (hq:0<q) (L:List ℕ) (small:∀i,Fintype.card (A i).Cells≤bound q (p+L.sum) L):
    Fintype.card (Key A q p)≤Amount (Fintype.card I) q p L:=by
  have cnt:Fintype.card (Cells A)≤(bound q (p+L.sum) L)^(Fintype.card I):=by
    rw [Fintype.card_pi]
    exact (Finset.prod_le_prod' fun i _=>small i).trans_eq (by simp)
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul cnt (SparseSimplex.size hq hp)).trans_eq (by unfold Amount;ring)

omit [∀i,Nonempty (S i)] [∀i,DecidableEq (S i)] [DecidableEq D] in
include sys allDiv in
theorem expand {p:ℕ} (hp:0<p) (f:((i:I)→S i)→R) (covered:f∈algebra A π p):
    ∃c:Key A (Fintype.card D) p→R,∀s,π^p∣f s-∑m,row allDiv A _ p s m*c m:=by
  classical
  choose P hP using covered
  let z (w:Cells A) (i:I):Fiber (A i) (w i)→R:=parameter (A i) (w i)
  choose coeff proof_ using fun w:Cells A=>SparseSimplex.features sys allDiv (z w) hp (P w)
  refine ⟨fun m=>coeff m.1 m.2,?_⟩
  intro s
  let w:Cells A:=fun i=>(A i).loc (s i)
  let t (i:I):Fiber (A i) (w i):=⟨s i,rfl⟩
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single w (fun u _ ne=>by simp [row,show (fun i=>(A i).loc (s i))≠u from Ne.symm ne]) (by simp)]
  simp only [row,show (fun i=>(A i).loc (s i))=w from rfl,if_true]
  have err:=dvd_add (hP w s (fun _=>rfl)) (proof_ w t)
  dsimp only [SparseSimplex.row,z,parameter,t] at err
  convert err using 1;ring

include sys allDiv nz in
theorem actual (z:∀i,S i→R) (raw:J→((i:I)→S i)→R)
    (inputs:∀j,∃P:Poly R I,∀s,raw j s=eval P (fun i=>z i (s i))) (L:List ℕ) (p:ℕ) (hp:0<p):
    ∃A:(i:I)→Atlas R (S i),Fintype.card (Key A (Fintype.card D) p)≤Amount (Fintype.card I) (Fintype.card D) p L ∧
      ∀f∈order π raw L,∃c:Key A (Fintype.card D) p→R,∀s,π^p∣f s-∑m,row allDiv A _ p s m*c m:=by
  obtain ⟨B,small,covered⟩:=schedule sys allDiv nz z raw inputs L p (p+L.sum) hp le_rfl
  exact ⟨B,size B hp Fintype.card_pos L small,fun f hf=>expand sys allDiv B hp f (covered hf)⟩

#print axioms size
#print axioms expand
#print axioms actual
end Paper7.SparseProductFeatures
