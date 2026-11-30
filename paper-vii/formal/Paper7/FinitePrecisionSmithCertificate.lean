import Paper7.FinitePrecisionSmithTrace
import Paper7.AlgebraSmithMatrices
import Batteries.Tactic.OpenPrivate

/-! The chronologically recorded swaps, shears and odd-unit normalizations give
invertible coordinate maps for the actual input matrix. -/

namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators Matrix
open AlgebraCapacity
open private prependEmbedding from Paper7.AlgebraRectSmith

private def scaleHead {p m : ℕ} (u v : Word p) (h : u*v=1) :
    (Fin (m+1) → Word p) ≃ₗ[Word p] (Fin (m+1) → Word p) where
  toFun x := Fin.cons (u*x 0) (fun i => x i.succ)
  invFun x := Fin.cons (v*x 0) (fun i => x i.succ)
  left_inv x := by
    funext i
    cases i using Fin.cases with
    | zero => change v*(u*x 0)=x 0; rw [←mul_assoc,mul_comm v u,h,one_mul]
    | succ => rfl
  right_inv x := by
    funext i
    cases i using Fin.cases with
    | zero => change u*(v*x 0)=x 0; rw [←mul_assoc,h,one_mul]
    | succ => rfl
  map_add' x y := by funext i; cases i using Fin.cases <;> simp [mul_add]
  map_smul' s x := by
    funext i
    cases i using Fin.cases with
    | zero => change u*(s*x 0)=s*(u*x 0); ring
    | succ => rfl

structure Certificate {p m n : ℕ} (B : Rect p m n) where
  form : RectSmith B
  exponent : Fin form.k → ℕ
  bounded : ∀ i, exponent i ≤ p
  diagonal : ∀ i, form.weight i = (2 : Word p)^exponent i

private noncomputable def append {p m n : ℕ} (B : Rect p (m+1) (n+1)) (g : Step p m n)
    (h : Correct B g) (C : Certificate g.tail) : Certificate B := by
  let M := placed B g.spot
  let a := M 0 0
  let d := (2 : Word p)^g.exponent
  let T := C.form
  have hv : g.unit * g.inv = 1 := by rw [h.unit_eq,h.inv_eq,unit_mul_inverse]
  have hd : d*g.unit = a := by
    change (2 : Word p)^g.exponent*g.unit = a
    rw [h.exp,h.unit_eq]
    exact reconstruct a
  have ad : a ∣ d := ⟨g.inv,by rw [←hd,mul_assoc,hv,mul_one]⟩
  have all_div (i j) : d ∣ M i j :=
    (power_dvd_word (h.exp ▸ order_le p a.val) _).mpr (h.minimum i j)
  have tail_div (b : Word p) (all : ∀ i j, b∣M i j) (i : Fin m) (j : Fin n) : b ∣ g.tail i j := by
    rw [h.tail_eq]
    exact dvd_sub (all _ _) (dvd_mul_of_dvd_left (all _ _) _)
  let er := Equiv.swap 0 g.spot.1
  let ec := Equiv.swap 0 g.spot.2
  let L := ((reorder er).trans (pivotChange g.col T.left)).trans (scaleHead g.unit g.inv hv)
  let R := (reorder ec).trans (pivotChange g.row T.right)
  let D : Fin (T.k+1) → Word p := Fin.cons d T.weight
  let ex : Fin (T.k+1) → ℕ := Fin.cons g.exponent C.exponent
  refine ⟨⟨T.k+1,prependEmbedding T.row,prependEmbedding T.col,L,R,D,?_,?_,?_⟩,ex,?_,?_⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact dvd_refl _
      | succ j => exact T.preserves d (tail_div d all_div) j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_succ_le_zero i.val hij).elim
      | succ j => exact T.ordered i j (Fin.succ_le_succ_iff.mp hij)
  · intro b hall i
    have hm (i j) : b ∣ M i j := hall _ _
    cases i using Fin.cases with
    | zero => exact (hm 0 0).trans ad
    | succ i => exact T.preserves b (tail_div b hm) i
  · intro x y
    let x' := reorder er x
    let y' := reorder ec y
    have perm : rectPair M x' y' = rectPair B x y := by
      unfold rectPair
      calc
        _ = ∑ i, ∑ j, B (er i) j * x (er i) * y j :=
          Finset.sum_congr rfl (fun i _ => Equiv.sum_comp ec (fun j => B (er i) j*x (er i)*y j))
        _ = _ := Equiv.sum_comp er (fun i => ∑ j, B i j*x i*y j)
    have tail : (fun i j => M i.succ j.succ-M 0 0*g.col i*g.row j) = g.tail := by
      funext i j
      change M i.succ j.succ-M 0 0*g.col i*g.row j = g.tail i j
      rw [h.tail_eq,←h.col_eq]
    rw [←perm,rect_pivot_identity M g.col g.row h.col_eq h.row_eq,tail,T.pairing,Fin.sum_univ_succ]
    change a * (x' 0+∑ i, g.col i*x' i.succ) * (y' 0+∑ j, g.row j*y' j.succ) + _ =
      d * (g.unit*(x' 0+∑ i, g.col i*x' i.succ)) * (y' 0+∑ j, g.row j*y' j.succ) + _
    rw [←mul_assoc d g.unit,hd]
    rfl
  · intro i
    cases i using Fin.cases with
    | zero => change g.exponent ≤ p; rw [h.exp]; exact order_le p a.val
    | succ i => exact C.bounded i
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact C.diagonal i

noncomputable def Trace.certificate {p : ℕ} : {m n : ℕ} → (T : Trace p m n) →
    (B : Rect p m n) → T.Valid B → Certificate B
  | _, _, .noRows n, _, _ =>
    ⟨⟨0,Function.Embedding.refl _,⟨Fin.elim0,fun i => i.elim0⟩,
      LinearEquiv.refl _ _,LinearEquiv.refl _ _,Fin.elim0,fun i => i.elim0,fun _ _ i => i.elim0,
      fun _ _ => by simp [rectPair]⟩,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | _, _, .noCols m, _, _ =>
    ⟨⟨0,⟨Fin.elim0,fun i => i.elim0⟩,Function.Embedding.refl _,
      LinearEquiv.refl _ _,LinearEquiv.refl _ _,Fin.elim0,fun i => i.elim0,fun _ _ i => i.elim0,
      fun _ _ => by simp [rectPair]⟩,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | _, _, .next g t, B, h => append B g h.1 (t.certificate g.tail h.2)

/-- The certificate is reconstructed from the recorded input-dependent operations. -/
noncomputable def canonical {p m n : ℕ} (B : Rect p m n) : Certificate B :=
  (smith p m n B).value.certificate B (smith_valid _ _ B)

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.canonical
