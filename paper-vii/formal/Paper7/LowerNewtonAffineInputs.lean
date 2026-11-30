import Paper7.LowerNewtonAcquisition
import Paper7.NormalBarrierSparseWalshCIBitRows

/-! Public affine ambient embeddings are evaluated for every retained input.
Each coefficient list is materialized and every multiply/add and output bit
is charged. The target still receives the original encoded coordinate words. -/

namespace Paper7.LowerNewton.FactorialSupport

open Paper7.FinitePrecision Paper7.DenseNewton
open Paper7.NormalBarrier.SparseWalshCI.BitRows
open scoped BigOperators

structure Affine (w r : ℕ) where
  constant : Word w
  weights : Vector (Word w) r

def foldAffine (w : ℕ) : (r : ℕ) → (Fin r → Word w) → (Fin r → Word w) → Word w → Work (Word w)
  | 0, _, _, a => ⟨a,0⟩
  | r+1, c, x, a =>
    let t := foldAffine w r (fun i=>c i.succ) (fun i=>x i.succ) (a+c 0*x 0)
    ⟨t.value,t.operations+(code .mul w).length+(code .add w).length⟩

theorem dot_value (w r : ℕ) (c x : Fin r → Word w) (a : Word w) :
    (foldAffine w r c x a).value=a+∑i,c i*x i := by
  induction r generalizing a with
  | zero => simp [foldAffine]
  | succ r ih => simp [foldAffine,ih,Fin.sum_univ_succ,add_assoc]

theorem dot_cost (w r : ℕ) (c x : Fin r → Word w) (a : Word w) :
    (foldAffine w r c x a).operations=r*((code .mul w).length+(code .add w).length) := by
  induction r generalizing a with
  | zero => simp [foldAffine]
  | succ r ih => simp [foldAffine,ih,Nat.succ_mul]; omega

def affineInput {last : Fin r → ℕ} (w : ℕ) (E : Vector (Affine w r) d) (x : ClosedBox last) :
    Work (Vector BitStream.Tape d) :=
  Work.collect fun j =>
    let a := E[j]
    let t := foldAffine w r (fun i=>a.weights[i]) (fun i=>(x i).val) a.constant
    ⟨BitStream.low w t.value.val [],t.operations+w⟩

theorem affine_field {last : Fin r → ℕ} (w : ℕ) (E : Vector (Affine w r) d) (x : ClosedBox last) (j : Fin d) :
    BitStream.readLow w (affineInput w E x).value[j] =
      some ((E[j].constant+∑i,E[j].weights[i]*(x i).val).val,[]) := by
  simp [affineInput,Work.collect,dot_value,BitStream.low_inverse w _ (ZMod.val_lt _)]

theorem affine_cost {last : Fin r → ℕ} (w : ℕ) (E : Vector (Affine w r) d) (x : ClosedBox last) :
    (affineInput w E x).operations=d*(r*((code .mul w).length+(code .add w).length)+w) := by
  simp [affineInput,dot_cost]

theorem evaluated_at_every_node {r m p d w : ℕ} {last : Fin r → ℕ}
    (E : Vector (Affine w r) d) (program : Vector BitStream.Tape d → Work (Vector (Word p) m)) :
    (acquire last p (affineInput w E) program).encoding ≤
       (rows last p).length*d*(40*r*(w+1)^2+w) := by
  rw [(charged (last:=last) (affineInput w E) program).2.1]
  simp only [affine_cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have a := fee Op.mul w
  have b := fee Op.add w
  have small : r*((code Op.mul w).length+(code Op.add w).length) ≤ 40*r*(w+1)^2 := by
    calc
      _ ≤ r*(20*(w+1)^2+20*(w+1)^2) := Nat.mul_le_mul_left _ (Nat.add_le_add a b)
      _ = _ := by ring
  rw [Nat.mul_assoc (rows last p).length d]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right small w))

end Paper7.LowerNewton.FactorialSupport

#print axioms Paper7.LowerNewton.FactorialSupport.affine_field
#print axioms Paper7.LowerNewton.FactorialSupport.evaluated_at_every_node
