import Paper7.FinitePrecisionCells
import Paper7.FinitePrecisionWord
import Mathlib.Data.Nat.Log

/-!
# Local integrality of word gates with public nonunit division

The index of a gate is its maximum summed floor-logarithmic loss on an input
path. Binary gates take a maximum, so shared/reconverging dependencies are not
charged as separate losses.
-/

namespace Paper7.FinitePrecision

variable {ι : Type*} {side : ι → ℕ}

abbrev ClosedBox (last : ι → ℕ) := Box (fun i => last i + 1)

def Fits (side : ι → ℕ) (u : ℕ) (r last : ι → ℕ) : Prop :=
  ∀ i, r i + 2^u * last i < side i

def cellPoint (u : ℕ) (r last : ι → ℕ) (h : Fits side u r last)
    (y : ClosedBox last) : Box side := fun i =>
  ⟨r i + 2^u * (y i).val, lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (y i).isLt)) _) (h i)⟩

/-- Every fitting arithmetic subbox of this stride admits an ordinary word
program in its independent normalized coordinates. Offsets need not be chosen
as least residues, so the definition also handles translated subboxes. -/
def Local (u w : ℕ) (f : Box side → Word w) : Prop :=
  ∀ (r last : ι → ℕ) (h : Fits side u r last),
    WordGate (fun i => last i + 1) w (fun z => f (cellPoint u r last h z))

private theorem wordGate_comp {small : ι → ℕ} (e : Box small → Box side)
    (inp : ∀ w i, WordGate small w (fun y => ((e y i).val : Word w)))
    {w : ℕ} {f : Box side → Word w} (hf : WordGate side w f) :
    WordGate small w (fun y => f (e y)) := by
  induction hf with
  | input w i => exact inp w i
  | constant w z => exact WordGate.constant w z
  | add _ _ ia ib => exact ia.add ib
  | sub _ _ ia ib => exact ia.sub ib
  | mul _ _ ia ib => exact ia.mul ib
  | reciprocal _ h ih => exact ih.reciprocal (fun y => h (e y))
  | project h _ ih => exact ih.project h

private theorem cell_input (u w : ℕ) (r last : ι → ℕ) (h : Fits side u r last) (i : ι) :
    WordGate (fun j => last j + 1) w (fun z => ((cellPoint u r last h z i).val : Word w)) := by
  have hg := (WordGate.constant (side := fun j => last j+1) w (r i : ℤ)).add
    ((WordGate.constant w ((2 : ℤ)^u)).mul (WordGate.input w i))
  simpa only [Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, cellPoint,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hg

theorem wordGate_local (u : ℕ) {w : ℕ} {f : Box side → Word w} (hf : WordGate side w f) :
    Local u w f := fun r last h => wordGate_comp _ (fun v i => cell_input u v r last h i) hf

private theorem parent_fits (u t : ℕ) (r last : ι → ℕ) (h : Fits side (u+t) r last) :
    Fits side u r (fun i => 2^t * last i) := by
  intro i
  simpa only [pow_add, Nat.mul_assoc] using h i

private def zoom (t : ℕ) (last : ι → ℕ) (y : ClosedBox last) :
    ClosedBox (fun i => 2^t*last i) := fun i =>
  ⟨2^t*(y i).val, Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (y i).isLt))⟩

private theorem cell_compose (u t : ℕ) (r last : ι → ℕ) (h : Fits side (u+t) r last)
    (y : ClosedBox last) :
    cellPoint u r _ (parent_fits u t r last h) (zoom t last y) =
      cellPoint (u+t) r last h y := by
  funext i
  apply Fin.ext
  simp only [cellPoint, zoom, pow_add, Nat.mul_assoc]

theorem local_mono {u v w : ℕ} {f : Box side → Word w} (hf : Local u w f) (hu : u ≤ v) :
    Local v w f := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
  intro r last h
  have hg := hf r _ (parent_fits u t r last h)
  have hz (k : ℕ) (i : ι) : WordGate (fun j => last j+1) k
      (fun y => ((zoom t last y i).val : Word k)) := by
    simpa only [zoom, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow,
      Int.cast_ofNat] using
      (WordGate.constant (side := fun j => last j+1) k ((2 : ℤ)^t)).mul (WordGate.input k i)
  have hcomp := wordGate_comp (zoom t last) hz hg
  convert hcomp using 1
  funext y
  rw [cell_compose u t r last h y]

variable [Fintype ι] [DecidableEq ι]

/-- One lawful public quotient costs at most floor(log₂(a+1)) cell digits,
even if its input is merely known as a word at width a+w. -/
theorem local_public_shift {u w a : ℕ} {f : Box side → Word (a+w)}
    (hf : Local u (a+w) f) (legal : ∀ x, 2^a ∣ (f x).val) :
    Local (u + Nat.log 2 (a+1)) w (fun x => publicShift w a (f x)) := by
  classical
  let t := Nat.log 2 (a+1)
  intro r last h
  let parent := fun i => 2^t*last i
  have hpar : Fits side u r parent := parent_fits u t r last h
  obtain ⟨P,hP⟩ := wordGate_representation (hf r parent hpar)
  have hval (z : ClosedBox parent) :
      ((f (cellPoint u r parent hpar z)).val : ℤ) ≡
        MvPolynomial.eval (fun i => ((z i).val : ℤ)) P [ZMOD (2 : ℤ)^(a+w)] := by
    rw [← congrFun hP z]
    exact evaluateWord_residue _ _ _
  have hd (z : ClosedBox parent) : (2 : ℤ)^a ∣
      MvPolynomial.eval (fun i => ((z i).val : ℤ)) P := by
    have hh : (2 : ℤ)^a ∣ ((f (cellPoint u r parent hpar z)).val : ℤ) := by exact_mod_cast legal _
    have hc := (hval z).symm.of_dvd (pow_dvd_pow (2:ℤ) (Nat.le_add_right a w))
    exact Int.modEq_zero_iff_dvd.mp (hc.trans hh.modEq_zero_int)
  have he : a+2 ≤ 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a+1)
  obtain ⟨Q,hQ⟩ := local_quotient_polynomial a t he P hd
  have hout (y : ClosedBox last) :
      evaluateWord w Q y = publicShift w a (f (cellPoint (u+t) r last h y)) := by
    let z := zoom t last y
    have hv := hval z
    have eqn := hQ (fun i => last i+1) y z (fun _ => rfl)
    rw [eqn] at hv
    have hshift := ((wordShift_iff w a _ _).mpr hv).2
    change (MvPolynomial.eval (fun i => ((y i).val : ℤ)) Q : Word w) = _
    rw [← cell_compose u t r last h y]
    exact hshift.symm
  exact (funext hout) ▸ polynomial_wordGate (side := fun i => last i+1) w Q

/-- Numeric gate relation with explicit index equal to a longest path's
charged division depth. Every quotient is legal on all original input points. -/
inductive PathGate (side : ι → ℕ) : (u w : ℕ) → (Box side → Word w) → Prop
  | input (w : ℕ) (i : ι) : PathGate side 0 w (fun x => ((x i).val : Word w))
  | constant (w : ℕ) (z : ℤ) : PathGate side 0 w (fun _ => (z : Word w))
  | add {u v w f g} : PathGate side u w f → PathGate side v w g →
      PathGate side (max u v) w (fun x => f x + g x)
  | sub {u v w f g} : PathGate side u w f → PathGate side v w g →
      PathGate side (max u v) w (fun x => f x - g x)
  | mul {u v w f g} : PathGate side u w f → PathGate side v w g →
      PathGate side (max u v) w (fun x => f x * g x)
  | reciprocal {u w f g} : PathGate side u w f → (∀ x, f x * g x = 1) →
      PathGate side u w g
  | project {u w v f} (h : v ≤ w) : PathGate side u w f →
      PathGate side u v (fun x => narrow h (f x))
  | shift {u w a f} : PathGate side u (a+w) f → (∀ x, 2^a ∣ (f x).val) →
      PathGate side (u + Nat.log 2 (a+1)) w (fun x => publicShift w a (f x))

/-- Forward weighted-depth theorem for all finite computations in this model. -/
theorem pathGate_local {u w : ℕ} {f : Box side → Word w} (hf : PathGate side u w f) :
    Local u w f := by
  induction hf with
  | input w i => exact wordGate_local 0 (WordGate.input w i)
  | constant w z => exact wordGate_local 0 (WordGate.constant w z)
  | add _ _ ih ig =>
    exact fun r n h => (local_mono ih (le_max_left _ _) r n h).add
      (local_mono ig (le_max_right _ _) r n h)
  | sub _ _ ih ig =>
    exact fun r n h => (local_mono ih (le_max_left _ _) r n h).sub
      (local_mono ig (le_max_right _ _) r n h)
  | mul _ _ ih ig =>
    exact fun r n h => (local_mono ih (le_max_left _ _) r n h).mul
      (local_mono ig (le_max_right _ _) r n h)
  | reciprocal _ hunit ih =>
    exact fun r n h => (ih r n h).reciprocal (fun z => hunit (cellPoint _ r n h z))
  | project hd _ ih => exact fun r n h => (ih r n h).project hd
  | shift _ hlegal ih => exact local_public_shift ih hlegal

#print axioms wordGate_local
#print axioms local_mono
#print axioms local_public_shift
#print axioms pathGate_local

end Paper7.FinitePrecision
