import Paper7.AlgebraPermissionDegree
import Paper7.FinitePrecisionUnitCircuit

/-! A genuine unit-division program on the original constant-weight minor.
The compiled numerator is evaluated on the same group inputs. Its residue
is diagonal, with the computed nonzero denominator as every diagonal entry. -/

namespace Paper7.PermissionUnitPrice

open MvPolynomial PermissionDegree WordRestriction
open scoped Classical BigOperators

variable {N k K t u d : ℕ} {A O L F : Type} [Fintype A] [DecidableEq A]
  [CommRing O] [Field L] [Field F] (s : Source N k K u A)
  (word : CopyCuts.Port N K → HeavyWords.Word u A) (owned : ∀ p, word (pin s p) = s.words p.2)
  (coord : Fin t → Fin (u+1))
  (family : (j : Fin t) → (a : A) → ({p : CopyCuts.Port N K // word p (coord j) = a} → Bool) → O)

abbrev Slice (k : ℕ) := DecisionMinor.Slice (Fin k) (k / 2)
noncomputable def grid (x y : Slice k) := setting s (DecisionMinor.bits x) (DecisionMinor.bits y)

omit [Fintype A] [DecidableEq A] in
theorem models (root : Fin N) (large : 2 ≤ N) (x y : Slice k) :
    CopyCuts.countCNF root (grid s x y) = if x = y then 1 else 0 := by
  rw [grid, PermissionDegree.models s root large, DecisionMinor.identity]

private theorem mapped {I : Type} (φ : O →+* L) (b : I → O) (U : MvPolynomial I O) :
    eval (fun i => φ (b i)) (map φ U) = φ (eval b U) := by
  induction U using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, eval_X, hp]

variable (τ : RationalCircuit.Trace (Fin t) O)
theorem cleared_depth [Nontrivial O] :
    (UnitCircuit.num τ).totalDegree ≤ 2 ^ (UnitCircuit.compile τ.program).body.run mulLayer
      ((UnitCircuit.compile τ.program).numerator τ.output) :=
  dag_degree _ _

noncomputable def numerator : Matrix (Slice k) (Slice k) O :=
  fun x y => eval (entrances word coord family (grid s x y)) (UnitCircuit.num τ)

include owned in
theorem original (root : Fin N) (large : 2 ≤ N) (φ : O →+* L) (ψ : O →+* F) (inj : Function.Injective φ)
    (correct : ∀ x y : Slice k, ∃ v : O,
      UnitCircuit.run (RingHom.id O) τ (entrances word coord family (grid s x y)) = some v ∧
      ψ v = (CopyCuts.countCNF root (grid s x y) : F))
    (degree : (UnitCircuit.num τ).totalDegree ≤ d) :
    (UnitCircuit.compile τ.program).length ≤ 4 * τ.length + 1 ∧
      (φ.mapMatrix (numerator s word coord family τ)).rank = k.choose (k/2) ∧
      k.choose (k/2) ≤ (t + d).choose d := by
  let input (x y : Slice k) := entrances word coord family (grid s x y)
  let D (x y : Slice k) := ψ (eval (input x y) (UnitCircuit.den τ))
  let W := numerator s word coord family τ
  have entries (x y : Slice k) : D x y ≠ 0 ∧ ψ (W x y) = (if x = y then 1 else 0) * D x y := by
    obtain ⟨v, legal, result⟩ := correct x y
    have pair := UnitCircuit.run_polynomials (RingHom.id O) τ (input x y) v legal
    have unit : IsUnit (eval (input x y) (UnitCircuit.den τ)) := pair.1
    have cross : W x y = v * eval (input x y) (UnitCircuit.den τ) := pair.2
    refine ⟨(unit.map ψ).ne_zero, ?_⟩
    rw [cross, map_mul, result, models s root large]
    split <;> simp [D]
  have diag : ψ.mapMatrix W = Matrix.diagonal (fun x => D x x) := by
    ext x y
    change ψ (W x y) = _
    rw [(entries x y).2, Matrix.diagonal_apply]
    split <;> simp_all
  have det : (Matrix.diagonal (fun x => D x x)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun x _ => (entries x x).1)
  have full := IntegralOutputTransfer.full_rank_of_residue φ ψ inj W _ diag det
  have size : Fintype.card (Slice k) = k.choose (k/2) := by
    simp only [Slice, DecisionMinor.size, Fintype.card_fin]
  rw [size] at full
  obtain ⟨l, r, fact⟩ := realized s word owned coord family
  let P := map φ (UnitCircuit.num τ)
  let left (x : Slice k) (i : Fin t) := φ (l (DecisionMinor.bits x) i)
  let right (y : Slice k) (i : Fin t) := φ (r (DecisionMinor.bits y) i)
  have equal : φ.mapMatrix W = matrix P left right := by
    ext x y
    change φ (eval (input x y) (UnitCircuit.num τ)) = _
    rw [← mapped]
    apply congrArg (fun z => eval z P)
    funext i
    change φ (entrances word coord family (setting s (DecisionMinor.bits x) (DecisionMinor.bits y)) i) = _
    rw [fact, map_mul]
  have small : P.totalDegree ≤ (UnitCircuit.num τ).totalDegree := Finset.sup_mono (support_map_subset φ _)
  have upper := PermissionDegree.rank P left right (small.trans degree)
  rw [← equal, full] at upper
  exact ⟨UnitCircuit.compile_cost τ.program, full, upper⟩

#print axioms models
#print axioms cleared_depth
#print axioms original

end Paper7.PermissionUnitPrice
