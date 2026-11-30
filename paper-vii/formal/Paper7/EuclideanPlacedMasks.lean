import Paper7.EuclideanGlobalSignals
import Paper7.ExternalTwoSiteArrays
import Paper7.ExternalRegisterBranches
import Paper7.ExternalWordProduct

/-! Gates, their common input tests and their observed masks are evaluated
at the same global price and the same chosen normalized point. -/

noncomputable section

namespace Paper7.CitedEuclidean

open MaskRank SignalPrice ExternalPrice
open scoped BigOperators Classical

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (geom : Placed F₂ H)

theorem original_nine_scan (y : I → H) (varies : ∃ i j, y i ≠ y j)
    {B C : Type} [Fintype B] [DecidableEq B] [DecidableEq C] (bits : B → Type)
    [∀ i,Fintype (bits i)] [∀ i,DecidableEq (bits i)] {A : Format I}
    (gate : Word.Inputs bits → Finset C) (d : Finset C)
    (register : (i : B) → Labels A → Finset (bits i)) :
    let f := fun z => Word.mask d (gate z)
    let storage := GateScan.gate bits f
    GateScan.queries storage = 3^(Fintype.card (Sigma bits)) ∧
    (signalCopies geom y varies).value A (fun t => f (fun i => register i t)) ≤
      ∑ a ∈ GateScan.answer storage, ∏ i,(signalCopies geom y varies).value A
        (fun t => Word.mask (Word.slice bits a i) (register i t)) := by
  dsimp only
  rw [GateScan.original_support]
  exact ⟨GateScan.original_queries bits _,(original_nine geom y varies bits gate d register).2⟩

theorem gate_coefficients_unique {B C : Type} [Fintype B] [DecidableEq B] [DecidableEq C]
    (bits : B → Type) [∀ i,Fintype (bits i)] [∀ i,DecidableEq (bits i)]
    (gate : Word.Inputs bits → Finset C) (d : Finset C) (c : Finset (Sigma bits) → F₂)
    (expanded : Word.coefficient c = fun z => Word.mask d (gate (Word.slice bits z))) :
    c = Word.coefficient (fun z => Word.mask d (gate (Word.slice bits z))) :=
  Word.unique _ _ expanded

/-- The empty output mask is the constant-one table even when some test axis
is empty. Its normalized price is bounded by the price of the tensor unit. -/
theorem empty_mask (y : I → H) (varies : ∃ i j, y i ≠ y j)
    {A : Format I} {B : Type} [DecidableEq B] (register : Labels A → Finset B) :
    (fun t => Word.mask ∅ (register t)) = (1 : Array A) ∧
    (signalCopies geom y varies).value A (fun t => Word.mask ∅ (register t)) ≤ 1 := by
  exact Registers.empty_mask (signalCopies geom y varies).toSpectral register

theorem reused_register (y : I → H) (varies : ∃ i j, y i ≠ y j)
    {A : Format I} {B : Type} [DecidableEq B] (a b : Finset B) (register : Labels A → Finset B) :
    (signalCopies geom y varies).value A (fun t => Word.mask a (register t) * Word.mask b (register t)) =
      (signalCopies geom y varies).value A (fun t => Word.mask (a ∪ b) (register t)) :=
  congrArg ((signalCopies geom y varies).value A) (funext fun t => Word.merge a b (register t))

theorem addition_masks (y : I → H) (varies : ∃ i j, y i ≠ y j)
    {A : Format I} (a b : Labels A → ℕ) (P d : ℕ) (hd : d < 2 ^ P) :
    (signalCopies geom y varies).value A (fun t => Word.chi d ((a t + b t) % 2 ^ P)) ≤
      ∑ z ∈ Finset.antidiagonal d,
        (signalCopies geom y varies).value A (fun t => Word.chi z.1 (a t)) *
        (signalCopies geom y varies).value A (fun t => Word.chi z.2 (b t)) := by
  let left (z : ℕ × ℕ) : Array A := fun t => Word.chi z.1 (a t)
  let right (z : ℕ × ℕ) : Array A := fun t => Word.chi z.2 (b t)
  have table : (fun t => Word.chi d ((a t + b t) % 2 ^ P)) =
      ∑ z ∈ Finset.antidiagonal d, left z * right z := by
    funext t
    rw [Word.truncate hd]
    simpa only [Finset.sum_apply, Pi.mul_apply, left, right] using Word.addition d (a t) (b t)
  rw [table]
  exact (sum_bound (signalCopies geom y varies).toSpectral (Finset.antidiagonal d) _).trans
    (Finset.sum_le_sum fun z _ => matching (signalCopies geom y varies).toSpectral (left z) (right z))

/-- The original one-channel multiplication word, with its actual carry
bits and finite precision, uses the same coefficient row as matrix (5).
Both input registers can depend on every local test. -/
theorem multiplication_masks (y : I → H) (varies : ∃ i j, y i ≠ y j)
    {A : Format I} {P d : ℕ} (hd : d < 2 ^ P) (a b : Labels A → Fin (2 ^ P)) :
    (signalCopies geom y varies).value A (fun t => Word.chi d (((a t).val*(b t).val)%2^P)) ≤
      ∑ z ∈ Word.support (WordProduct.gate P d),
        (signalCopies geom y varies).value A (fun t => Word.mask z.toLeft (digits (fun _ : Fin 1 => a t))) *
        (signalCopies geom y varies).value A (fun t => Word.mask z.toRight (digits (fun _ : Fin 1 => b t))) := by
  let left (z : Finset (WordProduct.Bit P ⊕ WordProduct.Bit P)) : Array A :=
    fun t => Word.mask z.toLeft (digits (fun _ : Fin 1 => a t))
  let right (z : Finset (WordProduct.Bit P ⊕ WordProduct.Bit P)) : Array A :=
    fun t => Word.mask z.toRight (digits (fun _ : Fin 1 => b t))
  have eq : (fun t => Word.chi d (((a t).val*(b t).val)%2^P)) =
      ∑ z ∈ Word.support (WordProduct.gate P d),left z * right z := by
    funext t
    simpa only [Finset.sum_apply,Pi.mul_apply,left,right] using WordProduct.actual_expansion hd (a t) (b t)
  rw [eq]
  exact (sum_bound (signalCopies geom y varies).toSpectral _ _).trans
    (Finset.sum_le_sum fun z _ => matching (signalCopies geom y varies).toSpectral (left z) (right z))

theorem shifted_mask (y : I → H) (varies : ∃ i j, y i ≠ y j)
    {A : Format I} (a : Labels A → ℕ) (d b : ℕ) :
    (signalCopies geom y varies).value A (fun t => Word.chi d (a t / 2^b)) =
      (signalCopies geom y varies).value A (fun t => Word.chi (2^b*d) (a t)) :=
  congrArg ((signalCopies geom y varies).value A) (funext fun t => Word.shifted d (a t) b)

/-- A partial gate can use a finite total completion when the equality holds
on every realized argument tuple on the original rectangular test. -/
theorem realized_completion (y : I → H) (varies : ∃ i j, y i ≠ y j)
    {B : Type} [Fintype B] [DecidableEq B] (bits : B → Type)
    [∀ i,Fintype (bits i)] [∀ i,DecidableEq (bits i)] {A : Format I}
    (f : Word.Inputs bits → F₂) (register : (i : B) → Labels A → Finset (bits i))
    (actual : Array A) (agrees : ∀ t, actual t = f (fun i => register i t)) :
    (signalCopies geom y varies).value A actual ≤
      ∑ a ∈ Word.gateSupport bits f, ∏ i,(signalCopies geom y varies).value A
        (fun t => Word.mask (Word.slice bits a i) (register i t)) := by
  rw [show actual = fun t => f (fun i => register i t) from funext agrees]
  exact Word.gate_price bits (signalCopies geom y varies).toSpectral _ register

theorem guarded_branches (y : I → H) (varies : ∃ i j, y i ≠ y j)
    {A : Format I} {B : Type} (branches : Finset B) (guard result : B → Array A) :
    (signalCopies geom y varies).value A (∑ b ∈ branches, guard b * result b) ≤
      ∑ b ∈ branches, (signalCopies geom y varies).value A (guard b) * (signalCopies geom y varies).value A (result b) := by
  exact Registers.guarded_branches (signalCopies geom y varies).toSpectral branches guard result

/-- At a complete deterministic branch selector, each input picks one guard.
The resulting price bound applies directly to the observable selected output. -/
theorem selected_branches (y : I → H) (varies : ∃ i j, y i ≠ y j)
    {A : Format I} {B : Type} [DecidableEq B] (branches : Finset B)
    (choose : Labels A → B) (valid : ∀ t, choose t ∈ branches) (result : B → Array A) :
    (signalCopies geom y varies).value A (fun t => result (choose t) t) ≤
      ∑ b ∈ branches, (signalCopies geom y varies).value A (fun t => if choose t = b then 1 else 0) *
        (signalCopies geom y varies).value A (result b) := by
  exact Registers.selected_branches (signalCopies geom y varies).toSpectral branches choose valid result

#print axioms original_nine_scan
#print axioms gate_coefficients_unique
#print axioms empty_mask
#print axioms reused_register
#print axioms addition_masks
#print axioms multiplication_masks
#print axioms shifted_mask
#print axioms realized_completion
#print axioms guarded_branches
#print axioms selected_branches

end Paper7.CitedEuclidean
