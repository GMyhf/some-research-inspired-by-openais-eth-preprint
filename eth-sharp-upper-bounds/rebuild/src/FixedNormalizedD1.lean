import FixedNativeRate
import SharpFixedConcreteNativeJob
import SharpFixedNativeScalar
import Paper7.NativeDfsManuscript

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Concrete Incidence NativeIncidence

/-- The normalized graph and generated callback bank suffice to execute
the real D1 machine. Its source is the prepared descriptor, not yet the
canonical CNF word. The result is the real native coefficient file. -/
theorem normalized_sharp_run (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e B b K : ℕ,
      ∀ {n : ℕ} {F : Formula (Fin n)} (cs : List F) (hd : cs.Nodup)
        (hc : ∀ C, C∈cs) (hn : 0<n) (hk : ∀ C : F, C.val.card≤k)
        (density : ℝ) (_hdensity : 0 ≤ density)
        (_hs : (F.card : ℝ) ≤ density*n),
        let q := input cs hd hc hn
        let kind := emittedKind cs
        let bounded := concrete_arity_guard cs hd hc hn k hk
        let table := NativeCallbackBank.boundTable q kind (max k 3) bounded
        let s := NativeCallbackBank.nativeShape q kind (max k 3) bounded
        let a := countingJob q (NativeCallbackBank.descriptor s n) kind
        let P := A * (a.g.E + a.g.ell + declarationSize a.g + 1)^e
        let T := B * (table.cap+1)^b
        ∃ t : ℕ,
          (t : ℝ) ≤ (P : ℝ) * (T+1 : ℕ) * (2 : ℝ)^
            ((K : ℝ)*(8*(4*(k : ℝ)*density+1)+3)*CircuitBlocks.SparseCSP.rate n (max 1 (k : ℝ))) ∧
          FileCall.Returns Z o (Fields.word a.source) (Fields.word a.job.answer) t (P+4096*T) := by
  obtain ⟨L,l,B,b,actual⟩ := all_literal_callbacks k
  obtain ⟨Z,o,A,e,K,run⟩ := Raw.manuscript L l 1
  refine ⟨Z,o,A,e,B,b,K,?_⟩
  intro n F cs hd hc hn hk density hdensity hs
  dsimp only
  let q := input cs hd hc hn
  let kind := emittedKind cs
  let bound := concrete_arity_guard cs hd hc hn k hk
  let s := NativeCallbackBank.nativeShape q kind (max k 3) bound
  let a := countingJob q (NativeCallbackBank.descriptor s n) kind
  let table := NativeCallbackBank.boundTable q kind (max k 3) bound
  let T := B*(table.cap+1)^b
  have cap : a.g.p ≤ 1*(a.g.E+1) := by
    change n+1 ≤ 1*((Incidence.packed [] q.live).length+n+1)
    omega
  obtain ⟨t,ht,hret⟩ := run a T T (by change 0 < (1 : ℕ); decide) cap (actual cs hd hc hn hk)
  have edge : a.g.E ≤ 4*k*F.card+n := by
    change edges q ≤ _
    rw [exact_edge_extent cs hd hc hn]
    have h1 := (physical_exact_size cs hd hc k hk).1
    have h2 := (physical_exact_size cs hd hc k hk).2
    rw [←h1,Nat.mul_assoc]
    exact h2
  have pos : 0 < maximum a.g :=
    positive_maximum q (NativeCallbackBank.descriptor s n)
  have dg : maximum a.g ≤ max k 3 :=
    concrete_maximum_guard cs hd hc hn k hk _
  have price := SharpETH.Fixed.fee_for_fixed_layout density hdensity hs edge dg (.inr pos)
  have hp := mul_le_mul_of_nonneg_left price (Nat.cast_nonneg K : 0 ≤ (K : ℝ))
  have exp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  refine ⟨t,ht.trans ?_,hret⟩
  rw [mul_assoc (K : ℝ)] 
  exact mul_le_mul_of_nonneg_left exp (by positivity)

#print axioms normalized_sharp_run
end SharpETH.Fixed.ConcreteNative
