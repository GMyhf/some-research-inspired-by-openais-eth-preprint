import Paper7.AlgebraPermissionReceiverFalling
import Paper7.NormalBarrierIPDiagonal

/-! Arbitrarily chosen legal columns on the full, attained box have exact
universal inner width. A mixed difference of an arbitrary proposed matrix
factorization factors the nonzero factorial diagonal through the same width. -/
namespace Paper7.ReceiverSharp
open Finset Matrix Filtered FinitePrecision ReceiverCells ReceiverFeatures ReceiverFalling
variable {I X Y:Type} [Fintype I] [DecidableEq I] {side:I→ℕ} {p u:ℕ}

theorem upper (msg:X→Box side) (F:Box side→Y→Word p) (L:List ℕ)
    (hF:∀y,Staged side L p (fun x=>F x y)):
    Factors (fun x y=>F (msg x) y) (Fintype.card (Feature side (depthOfSchedule L) p)):=by
  let e:=(Fintype.equivFin (Feature side (depthOfSchedule L) p)).symm
  refine ⟨fun x i=>(basis (msg x) (e i):Word p),fun i y=>(amplitude F (e i) y:Word p),?_⟩
  funext x y
  rw [Matrix.mul_apply]
  have eq_:=represents F (fun y=>staged_local (hF y)) (msg x) y
  simp only [Int.cast_sum,Int.cast_mul] at eq_
  rw [←eq_]
  exact (Equiv.sum_comp e (fun m=>(basis (msg x) m:Word p)*(amplitude F m y:Word p))).symm

theorem lower (hp:0<p) {d:ℕ} (t:Factors (fun (x:Box side) (m:Feature side u p)=>value x m) d):
    Fintype.card (Feature side u p)≤d:=by
  classical
  let T:=Feature side u p
  let e:=(Fintype.equivFin T).symm
  let w (i:Fin (Fintype.card T)):=weight (e i)
  let R:=Word p
  letI:IsPrincipalIdealRing R:=IsPrincipalIdealRing.of_surjective (Int.castRingHom R) ZMod.intCast_surjective
  have least:=diagonal_least (AlgebraCapacity.binaryReduction p hp) (NormalBarrier.IPPrecision.residue_units p hp) w
  have hw (i:Fin (Fintype.card T)):w i≠0:=visible (e i)
  have hc:Nat.card {i//w i≠0}=Fintype.card T:=by simp [Nat.card_eq_fintype_card,hw]
  rw [hc] at least
  apply least.2
  obtain ⟨A,B,he⟩:=t
  let C (m:T) (j:Fin d):R:=∑z:ClosedBox (last m.1),signedWeight p m.2.val z*A (point m.1 z) j
  refine ⟨fun i j=>C (e i) j,fun j i=>B j (e i),?_⟩
  ext i j
  have col:=diagonal (e i) (e j)
  rw [column_formula,Finset.sum_apply] at col
  simp only [Pi.smul_apply,smul_eq_mul,near] at col
  calc
    Matrix.diagonal w i j = if e i=e j then weight (e i) else 0:=by
      by_cases q:i=j <;> simp [q,w]
    _ = ∑z:ClosedBox (last (e i).1),signedWeight p (e i).2.val z*value (point (e i).1 z) (e j):=col.symm
    _ = ∑z:ClosedBox (last (e i).1),∑b:Fin d,signedWeight p (e i).2.val z*A (point (e i).1 z) b*B b (e j):=by
      apply sum_congr rfl;intro z _
      have v:=congrFun (congrFun he (point (e i).1 z)) (e j)
      change value _ _=_ at v
      rw [v,Matrix.mul_apply,Finset.mul_sum]
      apply sum_congr rfl;intro b _;ring
    _ = _:=by rw [Finset.sum_comm];simp [C,Matrix.mul_apply,Finset.sum_mul]

theorem attained (side:I→ℕ) (L:List ℕ) (hp:0<p):
    (∀m:Feature side (depthOfSchedule L) p,Staged side L p (fun x=>value x m)) ∧
    IsLeast {d | Factors (fun (x:Box side) (m:Feature side (depthOfSchedule L) p)=>value x m) d}
      (Fintype.card (Feature side (depthOfSchedule L) p)):=by
  refine ⟨staged L,upper id _ L (staged L),fun _ h=>lower hp h⟩

#print axioms upper
#print axioms lower
#print axioms attained
end Paper7.ReceiverSharp
