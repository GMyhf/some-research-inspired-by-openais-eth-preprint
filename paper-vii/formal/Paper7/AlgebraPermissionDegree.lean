import Paper7.AlgebraWordFactors
import Paper7.AlgebraDecisionMinor
import Paper7.CapacityPatterns
import Paper7.SharedCircuit

/-! Polynomial readouts of the original one-route fixed split. Each
physical group product factors separately across the same row/column
partition. The formal total degree and the multiplication depth of the
actual shared DAG control the rank of the ordinary count and decision. -/

namespace Paper7.PermissionDegree

open Finset MvPolynomial WordRestriction SharedCircuit
open scoped BigOperators Classical

variable {t d : ℕ} {L : Type} [Field L]

theorem support_size (P : MvPolynomial (Fin t) L) (bound : P.totalDegree ≤ d) :
    P.support.card ≤ (t + d).choose d := by
  let place (s : P.support) : Sym (Option (Fin t)) d :=
    CapacityPatterns.padExponents ⟨s.val, (le_totalDegree s.property).trans bound⟩
  have distinct : Function.Injective place := fun a b h =>
    Subtype.ext (congrArg (fun z : CapacityPatterns.BoundedExponents (Fin t) d => z.val)
      (CapacityPatterns.padExponents_injective h))
  simpa [Sym.card_sym_eq_choose] using Fintype.card_le_of_injective place distinct

noncomputable def matrix {X Y : Type} (P : MvPolynomial (Fin t) L) (l : X → Fin t → L)
    (r : Y → Fin t → L) : Matrix X Y L :=
  fun x y => eval (fun i => l x i * r y i) P

theorem rank {X Y : Type} [Fintype X] [Fintype Y] (P : MvPolynomial (Fin t) L)
    (l : X → Fin t → L) (r : Y → Fin t → L) (bound : P.totalDegree ≤ d) :
    (matrix P l r).rank ≤ (t + d).choose d := by
  let left : Matrix X P.support L := fun x s => coeff s.val P * ∏ i, (l x i) ^ (s.val i)
  let right : Matrix P.support Y L := fun s y => ∏ i, (r y i) ^ (s.val i)
  have factor : matrix P l r = left * right := by
    ext x y
    rw [matrix, eval_eq', Matrix.mul_apply]
    dsimp only [left, right]
    rw [sum_coe_sort P.support (fun s => coeff s P * (∏ i, (l x i) ^ (s i)) * ∏ i, (r y i) ^ (s i))]
    apply sum_congr rfl
    intro s _
    simp [mul_pow, Finset.prod_mul_distrib, mul_assoc]
  rw [factor]
  exact ((Matrix.rank_mul_le_left left right).trans left.rank_le_card_width).trans
    (by simpa only [Fintype.card_coe] using support_size P bound)

def mulLayer {H I : Type} {n : ℕ} (g : ArithGate I H n) (old : Fin n → ℕ) : ℕ :=
  match g with
  | .input _ | .constant _ => 0
  | .oneMinus i => old i
  | .add i j | .sub i j => max (old i) (old j)
  | .mul i j => max (old i) (old j) + 1

theorem dag_degree {H I : Type} [CommRing H] [Nontrivial H] {n : ℕ} (p : Program (ArithGate I H) n) (i : Fin n) :
    (p.formal.values X i).totalDegree ≤ 2 ^ p.run mulLayer i := by
  induction p with
  | empty => exact i.elim0
  | @push n prev g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    have pair (j k : Fin n) :
        max (prev.formal.values X j).totalDegree (prev.formal.values X k).totalDegree ≤
          2 ^ max (prev.run mulLayer j) (prev.run mulLayer k) :=
      max_le ((ih j).trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
        ((ih k).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
    cases g with
    | input j => change (X (R := H) j).totalDegree ≤ 2 ^ 0; simp
    | constant c => change (C c : MvPolynomial I H).totalDegree ≤ 2 ^ 0; simp
    | add j k => exact (totalDegree_add ..).trans (pair j k)
    | sub j k => exact (totalDegree_sub ..).trans (pair j k)
    | oneMinus j =>
      exact (totalDegree_sub (1 : MvPolynomial I H) _).trans (max_le (by simp) (ih j))
    | mul j k =>
      apply (totalDegree_mul ..).trans
      have upper := pair j k
      change (prev.formal.values X j).totalDegree + (prev.formal.values X k).totalDegree ≤
        2 ^ (max (prev.run mulLayer j) (prev.run mulLayer k) + 1)
      rw [pow_succ]
      omega

variable {N k K u : ℕ} {A O F : Type} [Fintype A] [DecidableEq A]
  [CommRing O] [Field F] (s : Source N k K u A) (word : CopyCuts.Port N K → HeavyWords.Word u A)
  (owned : ∀ p, word (pin s p) = s.words p.2)

abbrev Input (N K : ℕ) := CopyCuts.Port N K → Bool
abbrev Side (k : ℕ) := Fin k → Bool

noncomputable def setting (x y : Side k) : Input N K :=
  assignment s (WordRestriction.signs x (fun i => !(y i)))

omit [Fintype A] [DecidableEq A] in
theorem models (root : Fin N) (large : 2 ≤ N) (x y : Side k) :
    CopyCuts.countCNF root (setting s x y) = DecisionMinor.number (fun _ => true) x y := by
  rw [setting, WordRestriction.count s root large]
  unfold DecisionMinor.number
  apply prod_congr rfl
  intro i _
  simp [WordRestriction.signs, SwitchRank.signs]

variable (coord : Fin t → Fin (u+1))

section Terms
variable {H : Type} [CommMonoid H]
  (family : (j : Fin t) → (a : A) → ({p : CopyCuts.Port N K // word p (coord j) = a} → Bool) → H)

def entrances (x : Input N K) (j : Fin t) := ∏ a, family j a (fun p => x p.val)

include owned in
theorem realized : ∃ l r : Side k → Fin t → H, ∀ x y j,
    entrances word coord family (setting s x y) j = l x j * r y j := by
  choose l r h using fun j => WordRestriction.product s word owned (coord j) (family j)
  exact ⟨fun x j => l j x, fun y j => r j (fun i => !(y i)), fun x y j => h j x (fun i => !(y i))⟩

end Terms

variable (family : (j : Fin t) → (a : A) → ({p : CopyCuts.Port N K // word p (coord j) = a} → Bool) → L)
variable (root : Fin N) (large : 2 ≤ N) (φ : O →+* L) (ψ : O →+* F) (inj : Function.Injective φ)
  (out : Input N K → O)

def Parity (observe : Input N K → F) : Prop := ∀ x y : Side k,
  observe (setting s x y) = (CopyCuts.countCNF root (setting s x y) : F)

def Promised (observe : Input N K → F) : Prop := ∀ x y : DecisionMinor.Slice (Fin k) (k/2),
  let input := setting s (DecisionMinor.bits x) (DecisionMinor.bits y)
  observe input = (CopyCuts.countCNF root input : F)

include owned large inj in
theorem original (P : MvPolynomial (Fin t) L) (bound : P.totalDegree ≤ d)
    (formula : ∀ x y, φ (out (setting s x y)) = eval (entrances word coord family (setting s x y)) P) :
    (((2 : F) = 0) → Parity s root (ψ ∘ out) → 2 ^ k ≤ (t + d).choose d) ∧
    (Promised s root (ψ ∘ out) →
        k.choose (k / 2) ≤ (t + d).choose d) := by
  obtain ⟨l, r, fact⟩ := realized s word owned coord family
  let W : Matrix (Side k) (Side k) O := fun x y => out (setting s x y)
  have eq : φ.mapMatrix W = matrix P l r := by
    ext x y
    change φ (out (setting s x y)) = _
    rw [formula x y]
    exact congrArg (fun z => eval z P) (funext (fact x y))
  have boundRank : (φ.mapMatrix W).rank ≤ (t + d).choose d := eq ▸ rank P l r bound
  have model := models s root large
  constructor
  · intro two correct
    have maxRank := SwitchRank.integral_rank φ ψ inj two (fun _ => true) W
      (fun x y => (correct x y).trans (congrArg (fun z : ℕ => (z : F)) (model x y)))
    simpa only [maxRank, Fintype.card_fin] using boundRank
  · intro correct
    have lower := DecisionMinor.rank_lower φ ψ inj (fun _ => true) (k / 2) W (by
      intro x y
      have value := model (DecisionMinor.bits x) (DecisionMinor.bits y)
      exact (correct x y).trans (congrArg (fun z : ℕ => (z : F)) value))
    simpa only [Fintype.card_fin] using lower.trans boundRank

include owned large inj in
theorem promise_only (P : MvPolynomial (Fin t) L) (bound : P.totalDegree ≤ d)
    (W : Matrix (DecisionMinor.Slice (Fin k) (k/2)) (DecisionMinor.Slice (Fin k) (k/2)) O)
    (formula : ∀ x y, φ (W x y) = eval (entrances word coord family
      (setting s (DecisionMinor.bits x) (DecisionMinor.bits y))) P)
    (correct : ∀ x y, ψ (W x y) = (CopyCuts.countCNF root
      (setting s (DecisionMinor.bits x) (DecisionMinor.bits y)) : F)) :
    k.choose (k/2) ≤ (t+d).choose d := by
  obtain ⟨l,r,fact⟩ := realized s word owned coord family
  have residues : ψ.mapMatrix W = 1 := by
    ext x y
    change ψ (W x y) = _
    rw [correct, models s root large, DecisionMinor.identity, Matrix.one_apply]
    split <;> simp
  have full := IntegralOutputTransfer.full_rank_of_residue φ ψ inj W 1 residues (by simp)
  have shape : φ.mapMatrix W = matrix P (fun x => l (DecisionMinor.bits x)) (fun y => r (DecisionMinor.bits y)) := by
    ext x y
    exact (formula x y).trans (congrArg (fun b => eval b P) (funext (fact _ _)))
  have cost := PermissionDegree.rank P (fun x => l (DecisionMinor.bits (t := k/2) x))
    (fun y => r (DecisionMinor.bits (t := k/2) y)) bound
  rw [← shape, full, DecisionMinor.size, Fintype.card_fin] at cost
  exact cost

include owned large inj in
theorem circuit {n : ℕ} (p : Program (ArithGate (Fin t) L) n) (i : Fin n)
    (formula : ∀ x y, φ (out (setting s x y)) = p.values (entrances word coord family (setting s x y)) i) :
    let d := 2 ^ p.run mulLayer i
    (((2 : F) = 0) → Parity s root (ψ ∘ out) → 2 ^ k ≤ (t+d).choose d) ∧
    (Promised s root (ψ ∘ out) →
      k.choose (k/2) ≤ (t+d).choose d) :=
  original s word owned coord family root large φ ψ inj out _ (dag_degree p i)
    (fun x y => (formula x y).trans (formal_output p _ i).symm)

#print axioms rank
#print axioms dag_degree
#print axioms models
#print axioms realized
#print axioms original
#print axioms promise_only
#print axioms circuit

end Paper7.PermissionDegree
