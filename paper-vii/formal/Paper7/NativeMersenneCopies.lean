import Paper7.NativeMersenneCosets

/-! Group the labelled-copy permanent by the underlying mode of each row.
The exact factorial multiplicities are determined by the finite fibres. -/
noncomputable section
namespace Paper7.NativeMersenne
open Equiv Matrix Finset
open scoped BigOperators

variable {I Z:Type*} [Fintype I] [Fintype Z] [DecidableEq I] [DecidableEq Z]

abbrev FiberOf (c:I→Z) (b:Z):= {i:I // c i=b}
def countOf (c:I→Z) (b:Z):ℕ:= Fintype.card (FiberOf c b)


def copyEquiv (col f:I→Z):
    (∀b,FiberOf f b≃FiberOf col b) ≃ {σ:Perm I // col∘σ=f} where
  toFun e:=⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩
  invFun σ b:=σ.val.subtypeEquiv (fun i=>by change f i=b ↔ col (σ.val i)=b;rw [←congrFun σ.property i];rfl)
  left_inv e:=by
    funext b;apply Equiv.ext;intro i;apply Subtype.ext
    rcases i with ⟨h,rfl⟩;rfl
  right_inv σ:=by apply Subtype.ext;ext i;rfl

theorem copy_count (col f:I→Z):
    Fintype.card {σ:Perm I // col∘σ=f}=
      if countOf f=countOf col then ∏b,(countOf col b).factorial else 0:=by
  classical
  rw [←Fintype.card_congr (copyEquiv col f),Fintype.card_pi]
  by_cases same:countOf f=countOf col
  · rw [if_pos same];apply Finset.prod_congr rfl;intro b _
    have eq:Fintype.card (FiberOf f b)=Fintype.card (FiberOf col b):=congrFun same b
    exact (Fintype.card_equiv (Fintype.equivOfCardEq eq)).trans (congrArg Nat.factorial eq)
  · rw [if_neg same];obtain ⟨b,diff⟩:=Function.ne_iff.mp same
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    apply Fintype.card_eq_zero_iff.mpr;refine ⟨fun e=>diff (Fintype.card_congr e)⟩

def rowSum {R:Type*} [CommSemiring R] (col:I→Z) (A:I→Z→R):R:=
    ∑f:I→Z, if countOf f=countOf col then ∏i,A i (f i) else 0

theorem labelled_copies {R:Type*} [CommSemiring R] (col:I→Z) (A:I→Z→R):
    (Matrix.of (fun j i=>A i (col j))).permanent=((∏b,(countOf col b).factorial:ℕ):R)*rowSum col A:=by
  classical
  let underlying:Perm I→(I→Z):=fun σ=>col∘σ
  let wt:(I→Z)→R:=fun f=>∏i,A i (f i)
  have id:(∑σ:Perm I,wt (underlying σ))=∑f:I→Z,∑_: {σ:Perm I // underlying σ=f},wt f:=by
    rw [←Fintype.sum_sigma (fun p:(f:I→Z) × {σ:Perm I // underlying σ=f}=>wt p.1)]
    exact ((Equiv.sigmaFiberEquiv underlying).sum_comp (fun σ=>wt (underlying σ))).symm.trans (by
      apply Finset.sum_congr rfl;intro p _;exact congrArg wt p.2.property)
  change (∑σ:Perm I,wt (underlying σ))=_
  rw [id,rowSum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro f _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change ((Fintype.card {σ:Perm I // col∘σ=f}:ℕ):R)*wt f=_
  rw [copy_count];by_cases h:countOf f=countOf col <;>simp [h,wt]

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.labelled_copies
