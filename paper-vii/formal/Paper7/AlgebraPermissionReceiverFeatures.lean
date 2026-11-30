import Paper7.AlgebraPermissionReceiverCells
import Mathlib.LinearAlgebra.Matrix.Rank

/-! One and the same integral feature map for all receiver columns, on
the actual sender messages, indexed by the retained nodes of the actual
nonempty normalized cells. Private receiver programs may differ by column. -/
namespace Paper7.ReceiverFeatures
open Finset FinitePrecision ReceiverCells
variable {I X Y:Type} [Fintype I] [DecidableEq I] {side:I→ℕ} {p u:ℕ}

def near (F:Box side→Y→Word p) (r:Cell side u) (z:ClosedBox (last r)):Y→Word p:=F (point r z)
def basis (x:Box side) (m:Feature side u p):ℤ:=if cell u x=m.1 then ∏i,binomial ((x i).val/2^u) (m.2.val i).val else 0
def amplitude (F:Box side→Y→Word p) (m:Feature side u p) (y:Y):ℤ:=(column (near F m.1) m.2.val y).val

theorem block (F:Box side→Y→Word p) (local_:∀y,Local u p (fun x=>F x y))
    (r:Cell side u) (z:ClosedBox (last r)) (y:Y):
    ∑m:{k:ClosedBox (last r)//retained p k},binomWeight p z m.val*column (near F r) m.val y=near F r z y:=by
  have built:CoordinateGates p (near F r):=fun y=>local_ y _ _ (fits r)
  let t:ClosedBox (last r)→Word p:=fun m=>binomWeight p z m*column (near F r) m y
  have discarded:(∑m:{k:ClosedBox (last r)//¬retained p k},t m.val)=0:=by
    apply sum_eq_zero;intro m _
    dsimp [t];rw [column_zero_unretained built m.property];simp
  have full:=congrFun (column_reconstruction (near F r) z) y
  change ∑m:{k:ClosedBox (last r)//retained p k},t m.val=_
  have all_:(∑m,t m)=near F r z y:=by simpa only [t,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using full
  rw [←Fintype.sum_subtype_add_sum_subtype (retained p) t,discarded,add_zero] at all_
  exact all_

theorem represents (F:Box side→Y→Word p) (local_:∀y,Local u p (fun x=>F x y)) (x:Box side) (y:Y):
    ((∑m:Feature side u p,basis x m*amplitude F m y:ℤ):Word p)=F x y:=by
  classical
  rw [Fintype.sum_sigma]
  let r:=cell u x
  have omit_ (l:Cell side u) (ne:l≠r):
      (∑m:{k:ClosedBox (last l)//retained p k},basis x (Sigma.mk l m)*amplitude F (Sigma.mk l m) y)=0:=by
    simp [basis,show cell u x≠l from Ne.symm ne]
  rw [sum_eq_single r (fun l _ hl=>omit_ l hl) (by simp)]
  have match_:=block F local_ r (normalize u x) y
  rw [show near F r (normalize u x) y=F x y from congrArg (fun v=>F v y) (gather u x)] at match_
  simpa only [basis,amplitude,show cell u x=r from rfl,if_true,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,ZMod.natCast_zmod_val,binomWeight] using match_

noncomputable def lift (msg:X→Box side) (F:Box side→Y→Word p) (u:ℕ):Matrix X Y ℤ:=
  fun x y=>∑m:Feature side u p,basis (msg x) m*amplitude F m y

theorem matrix [Fintype X] [Fintype Y] (msg:X→Box side) (F:Box side→Y→Word p) (L:List ℕ)
    (hF:∀y,Staged side L p (fun x=>F x y)):
    let K:Matrix X Y ℤ:=lift msg F (depthOfSchedule L)
    (∀x y,(K x y:Word p)=F (msg x) y) ∧
      Matrix.rank (fun (x:X) (y:Y)=>(K x y:ℚ))≤Fintype.card (Feature side (depthOfSchedule L) p):=by
  dsimp only
  let D:=depthOfSchedule L
  refine ⟨fun x y=>represents F (fun v=>staged_local (hF v)) (msg x) y,?_⟩
  let A:Matrix X (Feature side D p) ℚ:=fun x m=>basis (msg x) m
  let B:Matrix (Feature side D p) Y ℚ:=fun m y=>amplitude F m y
  have exact_:(fun (x:X) (y:Y)=>(lift msg F D x y:ℚ))=A*B:=by
    ext x y
    simp [lift,A,B,Matrix.mul_apply]
  rw [exact_]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

#print axioms block
#print axioms represents
#print axioms matrix
end Paper7.ReceiverFeatures
