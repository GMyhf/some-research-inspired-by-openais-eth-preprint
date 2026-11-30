import Paper7.AlgebraPermissionSparseMixedStep
import Paper7.AlgebraPermissionSparseSchedule

/-! Exact independent product-domain propagation through an arbitrary list
of quotient phases. Coordinate cell sets are refined independently of every
receiver program and all of its side-dependent constants. -/
namespace Paper7.SparseProductAtlas
open Finset SparseProductPoly SparseAtlas SparseRadix SparseLeaf SparseSchedule
variable {R I J D:Type} [CommRing R] [IsDomain R] [Fintype I] [DecidableEq I] {S:I→Type}
  [∀i,Fintype (S i)] [∀i,Nonempty (S i)] [∀i,DecidableEq (S i)]
  [Fintype D] [DecidableEq D] [Nonempty D] {π:R}
variable (A:(i:I)→Atlas R (S i))
abbrev Cells:=(i:I)→(A i).Cells
def models (π:R) (p:ℕ) (f:((i:I)→S i)→R):Prop:=∀w:Cells A,∃P:Poly R I,
  ∀s, (∀i,(A i).loc (s i)=w i)→π^p∣f s-eval P (fun i=>(A i).param (s i))
noncomputable def algebra (π:R) (p:ℕ):Subalgebra R (((i:I)→S i)→R) where
  carrier:=models A π p
  algebraMap_mem' t _:=⟨scalar t,fun s _=>by change _∣t-eval _ _;rw [eval_scalar,sub_self];exact dvd_zero _⟩
  add_mem':=by
    rintro f g h j w;obtain ⟨F,hw⟩:=h w;obtain ⟨G,gw⟩:=j w
    refine ⟨add F G,fun s hs=>?_⟩
    change _∣f s+g s-eval _ _
    rw [SparseProductPoly.eval_add];convert dvd_add (hw s hs) (gw s hs) using 1;ring
  mul_mem':=by
    rintro f g h j w;obtain ⟨F,hw⟩:=h w;obtain ⟨G,gw⟩:=j w
    refine ⟨mul F G,fun s hs=>?_⟩
    change _∣f s*g s-eval _ _
    rw [SparseProductPoly.eval_mul]
    convert dvd_add ((hw s hs).mul_right (g s)) ((gw s hs).mul_right (eval F (fun i=>(A i).param (s i)))) using 1;ring

variable (sys:Digits π D) (allDiv:∀x y:R,x∣y∨y∣x) (nz:π≠0) (a p:ℕ)
omit [Nonempty D] in
private theorem param_fiber {T:Type} [Fintype T] [DecidableEq T] (B:Atlas R T) (i:B.Cells) (s:Fiber B i):
    (refine_ B sys allDiv nz a p).param s.val=coord sys allDiv (parameter B i) nz a (Fintype.card D*(p+a)) s:=by
  rcases s with ⟨t,e⟩;subst i;rfl

omit [∀i,Nonempty (S i)] in
theorem advance (hp:0<p) (B:Subalgebra R (((i:I)→S i)→R)) (h:B≤algebra A π (p+a)):
    phase π a B≤algebra (fun i=>refine_ (A i) sys allDiv nz a p) π p:=by
  classical
  apply Algebra.adjoin_le
  intro f hf w
  let r (i:I):=(w i).1
  let z (i:I):Fiber (A i) (r i)→R:=parameter (A i) (r i)
  let g (s:(i:I)→Fiber (A i) (r i)):=f (fun i=>(s i).val)
  obtain ⟨P,old⟩:=h hf r
  obtain ⟨Q,new_⟩:=SparseMixedStep.quotient sys allDiv z nz (le_refl a) hp g P
    (fun s=>old (fun i=>(s i).val) (fun i=>(s i).property)) (fun i=>(w i).2)
  refine ⟨Q,?_⟩
  intro s at_
  have coarse (i:I):(A i).loc (s i)=r i:=congrArg Sigma.fst (at_ i)
  let t (i:I):Fiber (A i) (r i):=⟨s i,coarse i⟩
  have inner (i:I):address sys allDiv (z i) a _ (t i)=(w i).2:=by
    have eq_:Sigma.mk (r i) (address sys allDiv (z i) a _ (t i))=w i:=
      (next_fiber (A i) sys allDiv a p (r i) (t i)).symm.trans (at_ i)
    exact eq_of_heq (Sigma.mk.inj (eq_.trans (Sigma.eta (w i)).symm)).2
  have yt (i:I):(refine_ (A i) sys allDiv nz a p).param (s i)=_:=param_fiber sys allDiv nz a p (A i) (r i) (t i)
  simpa only [yt] using new_ t inner

include sys allDiv nz in
theorem schedule (z:∀i,S i→R) (raw:J→((i:I)→S i)→R)
    (inputs:∀j,∃P:Poly R I,∀s,raw j s=eval P (fun i=>z i (s i))) (L:List ℕ) (p P:ℕ) (hp:0<p) (budget:p+L.sum≤P):
    ∃A:(i:I)→Atlas R (S i),(∀i,Fintype.card (A i).Cells≤bound (Fintype.card D) P L) ∧ order π raw L≤algebra A π p:=by
  induction L generalizing p with
  | nil=>
    refine ⟨fun i=>plain (z i),fun i=>by simp [plain,bound],?_⟩
    apply Algebra.adjoin_le
    rintro f ⟨i,rfl⟩ _
    obtain ⟨F,h⟩:=inputs i
    exact ⟨F,fun s _=>by simp only [h,plain,sub_self,dvd_zero]⟩
  | cons a L ih=>
    have spend:p+a+L.sum≤P:=by simpa only [List.sum_cons,Nat.add_assoc] using budget
    obtain ⟨B,small,old⟩:=ih (p+a) (by omega) spend
    refine ⟨fun i=>refine_ (B i) sys allDiv nz a p,?_,advance B sys allDiv nz a p hp _ old⟩
    intro i
    apply (SparseAtlas.count (B i) sys allDiv nz a p).trans
    have compare:1+(Fintype.card D-1)*a*(Fintype.card D*(p+a))≤1+Fintype.card D*(Fintype.card D-1)*a*P:=by
      apply Nat.add_le_add_left
      calc
        _=Fintype.card D*(Fintype.card D-1)*a*(p+a):=by ring
        _≤_:=Nat.mul_le_mul_left _ (by omega)
    exact (Nat.mul_le_mul (small i) compare).trans_eq (by simp [bound,mul_comm])

#print axioms advance
#print axioms schedule
end Paper7.SparseProductAtlas
