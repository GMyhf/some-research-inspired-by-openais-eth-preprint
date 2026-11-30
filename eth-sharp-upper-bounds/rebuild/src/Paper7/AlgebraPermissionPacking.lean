import Paper7.ReadoutPacking
import Paper7.AlgebraPhysicalCells

/-! One factor per real owner on the full independent permission cube. At
any available precision at least twice the number of signs, the canonical
product admits an exact quotient whose low half is the original bit array. -/

namespace Paper7.PermissionPacking

open Finset ReadoutPacking PhysicalCells HCPermissions OrdinaryPermissions
open scoped BigOperators Classical

variable {P A : Type} [Fintype P] [Fintype A] [DecidableEq A] {w : ℕ}

def digit (b : Bool) : Fin 2 := ⟨b.toNat, by cases b <;> decide⟩
def bits (index : P ≃ Fin w) (x : P → Bool) : ReadoutPacking.Bits w := fun i => digit (x (index.symm i))
def number (index : P ≃ Fin w) (x : P → Bool) := (finFunctionFinEquiv (bits index x)).val

def payload (index : P ≃ Fin w) (owner : P → A) (a : A) (x : {p : P // owner p = a} → Bool) : ℕ :=
  ∑ p, (x p).toNat * 2 ^ (index p.val).val

def factor (index : P ≃ Fin w) (owner : P → A) (a : A) (x : {p : P // owner p = a} → Bool) :=
  1 + 2 ^ w * payload index owner a x

def aggregate (index : P ≃ Fin w) (owner : P → A) (x : P → Bool) :=
  ∏ a, factor index owner a (fun p => x p.val)

theorem all_digits (index : P ≃ Fin w) (owner : P → A) (x : P → Bool) :
    (∑ a, payload index owner a (fun p => x p.val)) = number index x := by
  let f (p : P) := (x p).toNat * 2 ^ (index p).val
  have regroup : (∑ a, ∑ p : {p : P // owner p = a}, f p.val) = ∑ p, f p := by
    rw [← Fintype.sum_sigma (fun z : Σ a : A, {p : P // owner p = a} => f z.2.val)]
    exact (Equiv.sigmaFiberEquiv owner).sum_comp f
  change (∑ a, ∑ p : {p : P // owner p = a}, f p.val) = _
  rw [regroup, number, finFunctionFinEquiv_apply]
  calc
    _ = ∑ i : Fin w, f (index.symm i) := (index.symm.sum_comp f).symm
    _ = _ := by simp [f, bits, digit]

theorem low_word (index : P ≃ Fin w) (owner : P → A) (x : P → Bool) :
    ((aggregate index owner x : ℕ) : Word w) = packed (bits index x) := by
  have expand : ((aggregate index owner x : ℕ) : Word w) =
      ∏ a, (1 + scale w * (payload index owner a (fun p => x p.val) : Word w)) := by
    simp [aggregate, factor, scale, Nat.cast_prod]
  rw [expand, product_one_add_squareZero univ (scale w) (scale_mul_self w),
    ← Nat.cast_sum, all_digits, packed_eq_cast]
  simp [number, scale]

def high (q : ℕ) (index : P ≃ Fin w) (owner : P → A) (x : P → Bool) : Fin (2 ^ q) :=
  ⟨aggregate index owner x % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem quotient (q : ℕ) (room : 2 * w ≤ q) (nonempty : 0 < w) (index : P ≃ Fin w)
    (owner : P → A) (x : P → Bool) :
    let a := (high q index owner x).val
    2 ^ w ∣ a - 1 ∧ (a - 1) / 2 ^ w % 2 ^ w = number index x := by
  let a := (high q index owner x).val
  let base := 2 ^ w
  have pos : 0 < base := Nat.two_pow_pos _
  have divisible : base * base ∣ 2 ^ q := by
    dsimp [base]; rw [← pow_add]; exact pow_dvd_pow _ (by omega)
  have val := congrArg ZMod.val (low_word index owner x)
  rw [ZMod.val_natCast, packed_val nonempty] at val
  have low : a % (base * base) = 1 + base * number index x :=
    (Nat.mod_mod_of_dvd _ divisible).trans val
  let carry := a / (base * base)
  have decomp := Nat.mod_add_div a (base * base)
  rw [low] at decomp
  have exposed : a - 1 = base * (number index x + base * carry) := by
    have exact : a = 1 + base * (number index x + base * carry) := by
      rw [← decomp]; dsimp only [carry]; ring
    omega
  have bounded : number index x < base := (finFunctionFinEquiv (bits index x)).isLt
  change base ∣ a - 1 ∧ (a - 1) / base % base = _
  rw [exposed, Nat.mul_div_cancel_left _ pos]
  exact ⟨dvd_mul_right _ _, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bounded]⟩

def recover (index : P ≃ Fin w) (q : ℕ) (a : Fin (2 ^ q)) (p : P) : Bool :=
  decide (finFunctionFinEquiv.symm (⟨(a.val - 1) / 2 ^ w % 2 ^ w,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ w)) (index p) = 1)

theorem recover_all (q : ℕ) (room : 2 * w ≤ q) (nonempty : 0 < w) (index : P ≃ Fin w)
    (owner : P → A) (x : P → Bool) : recover index q (high q index owner x) = x := by
  funext p
  have val := (quotient q room nonempty index owner x).2
  have packed : (⟨((high q index owner x).val - 1) / 2 ^ w % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ w)) =
      finFunctionFinEquiv (bits index x) := Fin.ext val
  unfold recover
  rw [packed, Equiv.symm_apply_apply]
  simp only [bits, Equiv.symm_apply_apply]
  cases x p <;> rfl

variable {N K : ℕ} (root : Fin N) (seed : HCPermissions.P (K := K) (HCSwitch.loopless N) → Bool)

theorem original_size :
    let vars := Fintype.card (OccurrenceCycle.Copy (template (K := K) (HCSwitch.loopless N) root))
    let ports := Fintype.card (CopyCuts.Port N K)
    3 * ports ≤ vars ∧ 6 * ports ≤ Fintype.card (CNFCloning.Position (PhysicalCells.F root seed) × Bool) := by
  dsimp only
  let S := template (K := K) (HCSwitch.loopless N) root
  have count : Fintype.card (OccurrenceCycle.Copy S) = lengthSum S := OccurrenceCycle.copy_count S
  have low : 3 * Fintype.card (CopyCuts.Port N K) ≤ lengthSum S := by
    dsimp only [S, template]; rw [occurrences_raw]
    simp only [CopyCuts.Port, CopyCuts.Edge, Fintype.card_prod, Fintype.card_fin]; omega
  have top : lengthSum S ≤ lengthSum (PhysicalCells.F root seed) := by
    change lengthSum S ≤ lengthSum (FixedClause.sourceAt S _ ++ OccurrenceCycle.implications S)
    have h : lengthSum (FixedClause.sourceAt S (atPos S seed)) = lengthSum S := by
      simp only [lengthSum, FixedClause.sourceAt, List.map_ofFn, Function.comp_def, List.length_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map S List.length)
    change lengthSum S ≤ _
    simpa only [lengthSum, List.map_append, List.sum_append] using Nat.le_add_right (lengthSum S) (lengthSum (OccurrenceCycle.implications S)) |>.trans_eq
      (congrArg (· + lengthSum (OccurrenceCycle.implications S)) h.symm)
  refine ⟨low.trans_eq count.symm, ?_⟩
  have eq : Fintype.card (CNFCloning.Position (PhysicalCells.F root seed) × Bool) =
      lengthSum (PhysicalCells.F root seed) * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool, PhysicalCells.positions]
  rw [eq]
  omega

#print axioms all_digits
#print axioms low_word
#print axioms quotient
#print axioms recover_all
#print axioms original_size

end Paper7.PermissionPacking
