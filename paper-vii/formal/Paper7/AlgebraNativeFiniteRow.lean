import Paper7.AlgebraNativeWordCoordinates
import Paper7.AlgebraNativeRowPoles

/-! The actual mixed-width row. Each private operand is projected to
the accumulator width, multiplied by a public integral coefficient,
and summed. A single coordinatewise exact shift returns the result. -/

namespace Paper7.NativeRow

open TruncatedProbeMenu NativeCauchy NativeCongruence NativeFinite Finset
open scoped BigOperators

variable {a u M : ℕ}

noncomputable def scaled (i : Index a u M) : Base :=
  Classical.choose (clears_above (coefficient M i.1 i.2) (pole_budget i))

theorem scaled_spec (i : Index a u M) :
    rationalMap (scaled i)=(2 : ℚ)^(budget a u M)*coefficient M i.1 i.2 :=
  Classical.choose_spec (clears_above (coefficient M i.1 i.2) (pole_budget i))

variable {A R J : Type} [CommRing A] [CommRing R] [Algebra Base A]
  [Fintype J] [Algebra ℚ R]

noncomputable def term (κ : Base→+*A) (w : ℕ) (W : Index a u M→ℕ)
    (hw : ∀i,budget a u M+w ≤ W i) (x : (i : Index a u M)→NativeWords.Word A (W i))
    (i : Index a u M) : NativeWords.Word A (budget a u M+w) :=
  NativeWords.reduce A _ (κ (scaled i))*down (hw i) (x i)

noncomputable def numerator (κ : Base→+*A) (w : ℕ) (W : Index a u M→ℕ)
    (hw : ∀i,budget a u M+w ≤ W i) (x : (i : Index a u M)→NativeWords.Word A (W i)) :=
  ∑i,term κ w W hw x i

noncomputable def output (b : Module.Basis J Base A) (κ : Base→+*A)
    (w : ℕ) (W : Index a u M→ℕ) (hw : ∀i,budget a u M+w ≤ W i)
    (x : (i : Index a u M)→NativeWords.Word A (W i)) :=
  divide b w (budget a u M) (numerator κ w W hw x)

omit [Algebra Base A] [Algebra ℚ R] in
theorem term_reduce (κ : Base→+*A) (w : ℕ) (W : Index a u M→ℕ)
    (hw : ∀i,budget a u M+w ≤ W i) (x : Index a u M→A) (i : Index a u M) :
    term κ w W hw (fun i=>NativeWords.reduce A (W i) (x i)) i=
      NativeWords.reduce A _ (κ (scaled i)*x i) := by
  rw [term,down_reduce,map_mul]

omit [Algebra Base A] [Algebra ℚ R] in
theorem numerator_reduce (κ : Base→+*A) (w : ℕ) (W : Index a u M→ℕ)
    (hw : ∀i,budget a u M+w ≤ W i) (x : Index a u M→A) :
    numerator κ w W hw (fun i=>NativeWords.reduce A (W i) (x i))=
      NativeWords.reduce A _ (∑i,κ (scaled i)*x i) := by
  simp only [numerator,term_reduce,map_sum]

omit [Algebra Base A] in
theorem scaled_embed (ι : A→+*R) (κ : Base→+*A)
    (comm : ι.comp κ=(algebraMap ℚ R).comp rationalMap) (i : Index a u M) :
    ι (κ (scaled i))=(2 : R)^(budget a u M)*algebraMap ℚ R (coefficient M i.1 i.2) := by
  have h := DFunLike.congr_fun comm (scaled i)
  simpa only [RingHom.comp_apply,scaled_spec,map_mul,map_pow,map_ofNat] using h

omit [Algebra Base A] in
theorem cleared_sum (ι : A→+*R) (inj : Function.Injective ι) (κ : Base→+*A)
    (comm : ι.comp κ=(algebraMap ℚ R).comp rationalMap)
    (p : ℕ) (x : Index a u M→A) (z e : A)
    (correct : (∑i,algebraMap ℚ R (coefficient M i.1 i.2)*ι (x i))=
      ι z+(2 : R)^p*ι e) :
    (∑i,κ (scaled i)*x i)=(2 : A)^(budget a u M)*(z+(2 : A)^p*e) := by
  apply inj
  simp only [map_sum,map_mul,scaled_embed ι κ comm,map_add,map_pow,map_ofNat]
  simp only [mul_assoc]
  rw [←mul_sum,correct]

theorem finite_correct (b : Module.Basis J Base A) (ι : A→+*R)
    (inj : Function.Injective ι) (κ : Base→+*A)
    (comm : ι.comp κ=(algebraMap ℚ R).comp rationalMap)
    {p w : ℕ} (pw : p ≤ w) (W : Index a u M→ℕ)
    (hw : ∀i,budget a u M+w ≤ W i) (x : Index a u M→A) (z : A)
    (correct : Close ι p (∑i,algebraMap ℚ R (coefficient M i.1 i.2)*ι (x i)) (ι z)) :
    Legal b w (budget a u M) (numerator κ w W hw (fun i=>NativeWords.reduce A (W i) (x i))) ∧
    down pw (output b κ w W hw (fun i=>NativeWords.reduce A (W i) (x i)))=NativeWords.reduce A p z := by
  obtain ⟨e,he⟩ := correct
  have eqn := cleared_sum ι inj κ comm p x z e he
  have hs := divide_scaled b w (budget a u M) (z+(2 : A)^p*e)
  rw [numerator_reduce,eqn]
  refine ⟨hs.1,?_⟩
  change down pw (divide b w (budget a u M)
    (numerator κ w W hw (fun i=>NativeWords.reduce A (W i) (x i))))=_
  rw [numerator_reduce,eqn,hs.2,down_reduce,map_add,map_mul,map_pow,map_ofNat,
    NativeWords.two_zero,zero_mul,add_zero]

#print axioms scaled_spec
#print axioms finite_correct

end Paper7.NativeRow
