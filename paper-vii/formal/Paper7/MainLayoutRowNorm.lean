import Paper7.MainLayoutMatrixNorm
import Paper7.MainLayoutDenominator

/-! Fixed-denominator height of every replacement row. The bounds hold for
the absolute sum of coefficients through every degree cutoff, hence include
the entire finite polynomial and survive addition of copied columns. -/

namespace Paper7.MainLayout
open scoped BigOperators Polynomial
open Polynomial

def coeffNorm (n:ℕ) (p:ℤ[X]) : ℤ := ∑j∈Finset.range (n+1),|p.coeff j|

theorem coeffNorm_nonneg (n:ℕ) (p:ℤ[X]) : 0≤coeffNorm n p := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem coeffNorm_add (n:ℕ) (p q:ℤ[X]) : coeffNorm n (p+q)≤coeffNorm n p+coeffNorm n q := by
  unfold coeffNorm
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => by rw [coeff_add]; exact abs_add_le ..)

theorem coeffNorm_sub (n:ℕ) (p q:ℤ[X]) : coeffNorm n (p-q)≤coeffNorm n p+coeffNorm n q := by
  unfold coeffNorm
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => by rw [coeff_sub]; exact abs_sub ..)

theorem coeffNorm_C (n:ℕ) (z:ℤ) : coeffNorm n (C z)=|z| := by
  simp only [coeffNorm,coeff_C,abs_ite,abs_zero,Finset.sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,if_true]

theorem coeffNorm_C_mul (n:ℕ) (z:ℤ) (p:ℤ[X]) : coeffNorm n (C z*p)=|z| * coeffNorm n p := by
  simp [coeffNorm,abs_mul,Finset.mul_sum]

theorem coeffNorm_X_mul (n:ℕ) (p:ℤ[X]) : coeffNorm n (X*p)≤coeffNorm n p := by
  unfold coeffNorm
  rw [Finset.sum_range_succ',Finset.sum_range_succ]
  simp only [coeff_X_mul_zero,abs_zero,add_zero,coeff_X_mul]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem bump_norm {Q:ℕ} (n:ℕ) (S:Finset (Fin Q)) :
    coeffNorm n (intBump S)≤(siteDen S:ℤ)*2^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [intBump,siteDen] using (coeffNorm_C n (1:ℤ)).le
  | insert i S fresh ih =>
    rw [intBump,Finset.prod_insert fresh,sub_mul]
    change coeffNorm n (C ((i.val+1:ℕ):ℤ)*intBump S-X*intBump S)≤_
    have cur := coeffNorm_sub n (C ((i.val+1:ℕ):ℤ)*intBump S) (X*intBump S)
    rw [coeffNorm_C_mul,abs_of_nonneg (Nat.cast_nonneg _)] at cur
    apply cur.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)) ((coeffNorm_X_mul _ _).trans ih)).trans
    have step : siteDen (insert i S)=(i.val+1)*siteDen S := by simp [siteDen,fresh]
    rw [step,Finset.card_insert_of_notMem fresh,pow_succ,Nat.cast_mul]
    change _≤((i.val+1:ℕ):ℤ)*((siteDen S:ℤ))*((2:ℤ)^S.card*2)
    have z : 1≤((i.val+1:ℕ):ℤ) := by exact_mod_cast Nat.succ_pos i.val
    have p0 : 0≤(siteDen S:ℤ)*2^S.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_right z p0]

variable {Q:ℕ} {A:Type} [LinearOrder A] [Fintype A]

omit [Fintype A] in
theorem entry_norm (n lo k:ℕ) (u y:Label (Fin Q) A) :
    coeffNorm n (intRow lo k u y)≤(Q.factorial:ℤ)*
      ((if u=y then (k.factorial:ℤ) else 0)+(1+2^Q)*|intMatrix lo k u y|) := by
  let m := intMatrix lo k u y
  let S := mismatch u y
  let d := siteDen S
  let a : ℤ := if u=y then k.factorial else 0
  have a0 : 0≤a := by dsimp [a]; split <;> positivity
  have den : ((Q.factorial/d:ℕ):ℤ)*(d:ℤ)=Q.factorial := by exact_mod_cast Nat.div_mul_cancel (siteDen_dvd S)
  have sites : S.card≤Q := by simpa using Finset.card_le_univ S
  have bnd : coeffNorm n (intBump S) ≤ (d:ℤ)*2^Q :=
    (bump_norm n S).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) sites) (Nat.cast_nonneg _))
  change coeffNorm n (C ((Q.factorial:ℤ)*(a-m))+C (((Q.factorial/d:ℕ):ℤ)*m)*intBump S)≤
    (Q.factorial:ℤ)*(a+(1+2^Q)*|m|)
  apply (coeffNorm_add ..).trans
  rw [coeffNorm_C,coeffNorm_C_mul,abs_mul,abs_mul]
  have f0 : (0:ℤ)≤Q.factorial := Nat.cast_nonneg _
  have e0 : (0:ℤ)≤((Q.factorial/d:ℕ):ℤ) := Nat.cast_nonneg _
  simp only [abs_of_nonneg f0,abs_of_nonneg e0]
  have gap : |a-m|≤a+|m| := (abs_sub ..).trans_eq (by rw [abs_of_nonneg a0])
  apply (add_le_add (mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left bnd (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))).trans_eq
  calc
    _ = (Q.factorial:ℤ)*(a+|m|)+(((Q.factorial/d:ℕ):ℤ)*(d:ℤ))*2^Q*|m| := by ring
    _ = _ := by rw [den]; ring

theorem cleared_row_norm [NeZero Q] (n lo k:ℕ) (extent:lo+k≤Q) (u:Label (Fin Q) A) :
    (∑y,coeffNorm n (intRow lo k u y))≤(k.factorial*Q.factorial:ℕ)*
      (1+(1+(2:ℤ)^Q)*(k+1:ℕ)*(4*Q)^k) := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun y _ => entry_norm n lo k u y)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true] at bound
  have norm := intMatrix_norm (T := Fin Q) lo k (by simpa using extent) u
  rw [Fintype.card_fin] at norm
  apply bound.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left norm
    (show 0≤1+(2:ℤ)^Q by positivity)) _) (Nat.cast_nonneg _)).trans_eq
  push_cast
  ring

variable {V I F K:Type} [Fintype V] [DecidableEq V] {target:I→V} {owner:I→F}

theorem push_coeffNorm {B:Type} [Fintype B] (n:ℕ) (cell:B→Option V) (m:B→ℤ[X]) :
    (∑v,coeffNorm n (pushRow cell m v))≤∑y,coeffNorm n (m y) := by
  classical
  have localBound (v:V) : coeffNorm n (pushRow cell m v)≤
      ∑y,if cell y=some v then coeffNorm n (m y) else 0 := by
    unfold pushRow
    induction (Finset.univ : Finset B) using Finset.induction_on with
    | empty => simp [coeffNorm]
    | insert y S fresh ih =>
      rw [Finset.sum_insert fresh,Finset.sum_insert fresh]
      apply (coeffNorm_add ..).trans
      apply add_le_add _ ih
      split <;> simp [coeffNorm]
  apply (Finset.sum_le_sum (fun v _ => localBound v)).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  cases e:cell y with
  | none => simp [coeffNorm_nonneg]
  | some v => simp

theorem physical_norm [NeZero Q] (P:Packing (Fin Q) A V I F K target owner)
    (n lo k:ℕ) (extent:lo+k≤Q) (i:I) :
    (∑v,coeffNorm n (intPhysical P lo k i v))≤(k.factorial*Q.factorial:ℕ)*
      (1+(1+(2:ℤ)^Q)*(k+1:ℕ)*(4*Q)^k) :=
  (push_coeffNorm n (P.cells (P.place i).1) (intRow lo k (P.place i).2)).trans
    (cleared_row_norm n lo k extent (P.place i).2)

end Paper7.MainLayout

#print axioms Paper7.MainLayout.physical_norm
