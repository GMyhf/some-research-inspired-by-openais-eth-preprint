import SharpFixedUniformDispatch
import SharpFixedOrderedCanonical

namespace SharpETH.Fixed.CanonicalDispatch
noncomputable section
open SharpUpper.Canonical CodeNormalization

def manuscriptRate (x : ℝ) : ℝ := x / Real.sqrt (Real.logb 2 x)
def regularizedRate (x : ℝ) : ℝ := x / Real.sqrt (Real.logb 2 (x+16))

/-- The two exponent scales agree within a constant factor on the original
range. No asymptotic or undecidable choice enters the estimate. -/
theorem manuscript_rate_comparison {x : ℝ} (hx : 20 ≤ x) :
    regularizedRate x ≤ manuscriptRate x ∧
    manuscriptRate x ≤ Real.sqrt 2 * regularizedRate x := by
  have xp : 0 < x := by linarith
  have xl : 1 < x := by linarith
  have x16 : x + 16 ≤ x*x := by
    nlinarith only [hx,mul_nonneg (show 0 ≤ x-20 by linarith) (show 0 ≤ x-1 by linarith)]
  have p : 0 < Real.logb 2 x := Real.logb_pos (by norm_num) xl
  have q : 0 < Real.logb 2 (x+16) := Real.logb_pos (by norm_num) (by linarith)
  have a : Real.logb 2 x ≤ Real.logb 2 (x+16) :=
    Real.logb_le_logb_of_le (by norm_num) xp (by linarith)
  have b : Real.logb 2 (x+16) ≤ 2 * Real.logb 2 x := by
    calc
      _ ≤ Real.logb 2 (x*x) := Real.logb_le_logb_of_le (by norm_num) (by linarith) x16
      _ = _ := by rw [Real.logb_mul xp.ne' xp.ne']; ring
  have ea := Real.sqrt_le_sqrt a
  have eb := Real.sqrt_le_sqrt b
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at eb
  constructor
  · exact div_le_div_of_nonneg_left xp.le (Real.sqrt_pos.mpr p) ea
  · unfold manuscriptRate regularizedRate
    rw [←mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.mpr p) (Real.sqrt_pos.mpr q)]
    calc
      _ ≤ x*(Real.sqrt 2*Real.sqrt (Real.logb 2 x)) := mul_le_mul_of_nonneg_left eb xp.le
      _ = _ := by ring

/-- Exact fixed-k numeric coefficient independent of the chosen density. -/
def manuscriptCoefficient (k K : Nat) : ℝ :=
  (K : ℝ) * (32*(k : ℝ)+11) * Real.sqrt (1+Real.logb 2 (8*max 1 (k : ℝ)))

theorem exponent_le_manuscript (k K : Nat) (i : Input) {d : ℝ}
    (hd : 0 ≤ d) (hn : 20 ≤ i.n) :
    exponent k K i d ≤ manuscriptCoefficient k K * (1+d) * manuscriptRate i.n := by
  have r : regularizedRate i.n ≤ manuscriptRate i.n :=
    (manuscript_rate_comparison (by exact_mod_cast hn)).1
  let s := Real.sqrt (1+Real.logb 2 (8*max 1 (k : ℝ)))
  have h0 : 0 ≤ s := Real.sqrt_nonneg _
  have hdense : 8*(4*(k : ℝ)*d+1)+3 ≤ (32*(k : ℝ)+11)*(1+d) := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith only [hd,hk]
  have hcoeff : (K : ℝ)*(8*(4*(k : ℝ)*d+1)+3)*s ≤ manuscriptCoefficient k K*(1+d) := by
    calc
      _ ≤ (K : ℝ)*((32*(k : ℝ)+11)*(1+d))*s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdense (Nat.cast_nonneg _)) h0
      _ = _ := by dsimp [manuscriptCoefficient,s]; ring
  apply mul_le_mul hcoeff r
  · unfold regularizedRate
    positivity
  · unfold manuscriptCoefficient
    positivity

/-- A finite product-form CNF has an exact raw-row representative on the
actual canonical typed endpoint. This does not compile official SAT record
or machine transports. -/
def ofFormula {n : Nat} (F : Formula (Fin n)) : Input :=
  ⟨n,formulaCodes F,F,formulaCodes_relation F⟩

theorem ofFormula_physicallyCanonical {n : Nat} (F : Formula (Fin n)) :
    physicallyCanonical (ofFormula F).rows := formulaCodes_physicallyCanonical F

theorem ofFormula_width {n k : Nat} (F : Formula (Fin n))
    (width : ∀ C ∈ F, (C : Clause (Fin n)).card ≤ k) : widthOK k (ofFormula F) := by
  intro r hr
  change r ∈ formulaCodes F at hr
  have mem : r ∈ F.image clauseCodes := by simpa [formulaCodes] using hr
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp mem
  simpa [clauseCodes,Finset.card_image_of_injective _ encodePair_injective] using width C hC

theorem ofFormula_size {n : Nat} (F : Formula (Fin n)) :
    size (ofFormula F) = n+F.card+1 := by
  simp [size,ofFormula,formulaCodes,Finset.card_image_of_injective _ clauseCodes_injective]

#print axioms manuscript_rate_comparison
#print axioms exponent_le_manuscript
#print axioms ofFormula_width
#print axioms ofFormula_size
end
end SharpETH.Fixed.CanonicalDispatch

