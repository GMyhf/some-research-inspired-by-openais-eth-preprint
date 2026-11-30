import FixedUniformFinish
import FixedCanonicalRate
import FixedCanonicalUnused
import CanonicalLength
import FixedRateRegularized

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Concrete Incidence NativeIncidence
open SharpUpper.Canonical (Rows source)
open scoped Classical

/-- Fixed-density canonical exact #SAT endpoint except for one explicit
physical producer of the real native graph and local table descriptor. -/
theorem canonical_uniform_once_produced {α : Type}
    (n : α→ℕ) (rows : α→Rows) (F : (i : α)→Formula (Fin (n i)))
    (cs : (i : α)→List (F i)) (hd : ∀ i, (cs i).Nodup)
    (hc : ∀ i (C : F i), C∈cs i) (hn : ∀ i, 0<n i)
    (k : ℕ) (hk : ∀ i (C : F i), C.val.card≤k)
    (legal : ∀ i, CodeNormalization.legal (n i) (rows i))
    (compat : ∀ i, CodeNormalization.hasDecodedRows (n i) (rows i) (legal i) (F i))
    (width : ∀ i r, r∈rows i → r.length≤k)
    (clause_len : ∀ i, (cs i).length≤(rows i).length) :
    let src := fun i => source (n i) (rows i)
    let a := fun i =>
      let q := input (cs i) (hd i) (hc i) (hn i)
      let kind := emittedKind (cs i)
      let s := NativeCallbackBank.nativeShape q kind (max k 3)
        (concrete_arity_guard (cs i) (hd i) (hc i) (hn i) k (hk i))
      countingJob q (NativeCallbackBank.descriptor s (n i)) kind
    Computes src (fun i => (a i).source) →
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ B e K : ℕ,
      ∀ i (density : ℝ) (_hdensity : 0≤density)
        (_hs : ((F i).card : ℝ) ≤ density*(n i)),
        let P := B*(n i+(rows i).length+1)^e
        ∃ t : ℕ, (t : ℝ) ≤ (P : ℝ)*(2 : ℝ)^
          (((K : ℝ)*(8*(4*(k : ℝ)*density+1)+3)*
            Real.sqrt (1+Real.logb 2 (8*max 1 (k : ℝ))))*
            ((n i : ℝ)/Real.sqrt (Real.logb 2 ((n i : ℝ)+16)))) ∧
          FileCall.Returns Z o (Fields.word (src i)) (Fields.word (SharpETH.Output.countWord (sourceCount (F i)))) t P := by
  intro src a producer
  have unused := computes_fixed_unused n rows F legal compat
  obtain ⟨Z,o,C,b,K,go⟩ := prepared_to_exact_uniform src n F cs hd hc hn k hk unused producer
  refine ⟨Z,o,C*(8+12*k+1)^b,2*b,K,?_⟩
  intro i density hdensity hs
  dsimp only
  let Q := (K : ℝ)*(8*(4*(k : ℝ)*density+1)+3)
  have q0 : 0≤Q := by dsimp [Q]; positivity
  let N := n i+(rows i).length+1
  have nz : 1≤N := by dsimp [N];omega
  have ns : 1≤N^2 := Nat.one_le_pow _ _ nz
  have len := canonical_length_poly (n i) k (rows i) (legal i) (width i)
  change (src i).length+n i+(rows i).length+1 ≤ (8+12*k)*N^2 at len
  have preSize : (src i).length+n i+(cs i).length+1+1 ≤ (8+12*k+1)*N^2 := by

    rw [Nat.add_mul, Nat.one_mul]
    have := clause_len i
    omega
  have pbound : C*((src i).length+n i+(cs i).length+1+1)^b≤(C*(8+12*k+1)^b)*N^(2*b) := by
    rw [Nat.pow_mul, Nat.mul_assoc,←Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left preSize _)
  have exponent := mul_le_mul_of_nonneg_left (SharpETH.Fixed.rate_regularized (n i) k) q0
  rw [←mul_assoc] at exponent
  have gain := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) exponent
  obtain ⟨t,time,ok⟩ := go i density hdensity hs
  refine ⟨t,time.trans ?_,space_mono ok pbound⟩
  exact mul_le_mul (Nat.cast_le.mpr pbound) gain (by positivity) (by positivity)

#print axioms canonical_uniform_once_produced
end SharpETH.Fixed.ConcreteNative
