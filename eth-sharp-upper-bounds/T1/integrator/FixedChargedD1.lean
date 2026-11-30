import FixedNormalizedD1
import FixedDescriptorBudget

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Concrete Incidence NativeIncidence

/-- Genuine fixed-width instance of D1 with time and visited interval
bounded using original parameters rather than descriptor or callback size.
The input tape here is still the generated descriptor. -/
theorem normalized_charged_run (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e K : ℕ,
      ∀ {n : ℕ} {F : Formula (Fin n)} (cs : List F) (hd : cs.Nodup)
        (hc : ∀ C, C∈cs) (hn : 0<n) (hk : ∀ C : F, C.val.card≤k)
        (density : ℝ) (_hdensity : 0 ≤ density)
        (_hs : (F.card : ℝ) ≤ density*n),
        let q := input cs hd hc hn
        let kind := emittedKind cs
        let s := NativeCallbackBank.nativeShape q kind (max k 3) (concrete_arity_guard cs hd hc hn k hk)
        let a := countingJob q (NativeCallbackBank.descriptor s n) kind
        let N := n+cs.length+1
        let P := C*(N+1)^e
        ∃ t : ℕ,
          (t : ℝ) ≤ (P : ℝ) * (2 : ℝ)^
            ((K : ℝ)*(8*(4*(k : ℝ)*density+1)+3)*CircuitBlocks.SparseCSP.rate n (max 1 (k : ℝ))) ∧
          FileCall.Returns Z o (Fields.word a.source) (Fields.word a.job.answer) t P := by
  obtain ⟨Z,o,A,e,B,b,K,run⟩ := normalized_sharp_run k
  let V := 4*k+4
  let U := 7*V+24*(4*k+1)+1
  let D := 3+V*2^(max k 3)*(U+max k 3+1)
  let J := 2*D+2*U+max k 3+4
  let M := 4*k+1+V+D+2
  let main := fun (N : ℕ) => A*(M*N^2)^e
  let leaf := fun (N : ℕ) => B*(J*N^2+1)^b
  have cost : PolyBound (fun N => main N*(leaf N+1) + main N + 4096*leaf N) := by
    dsimp only [main,leaf]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,f,pay⟩ := cost
  refine ⟨Z,o,C,f,K,?_⟩
  intro n F cs hd hc hn hk density hdensity hs
  dsimp only
  let N := n+cs.length+1
  let q := input cs hd hc hn
  let kind := emittedKind cs
  let bounded := concrete_arity_guard cs hd hc hn k hk
  let s := NativeCallbackBank.nativeShape q kind (max k 3) bounded
  let a := countingJob q (NativeCallbackBank.descriptor s n) kind
  let table := NativeCallbackBank.boundTable q kind (max k 3) bounded
  let P := A*(a.g.E+a.g.ell+declarationSize a.g+1)^e
  let T := B*(table.cap+1)^b
  obtain ⟨t,ht,hr⟩ := run cs hd hc hn hk density hdensity hs
  have caps := DescriptorBudget.concrete_bounds cs hd hc hn k hk
  have sz : a.g.E+a.g.ell+declarationSize a.g+1 ≤ M*N^2 := caps.2.2.2.2.2
  have cap : table.cap ≤ J*N^2 := caps.2.2.2.2.1
  have pg : P ≤ main N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sz _)
  have tg : T ≤ leaf N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right cap 1) _)
  have upper : main N*(leaf N+1)+main N+4096*leaf N ≤ C*(N+1)^f := pay N
  have space : P+4096*T ≤ C*(N+1)^f := by
    have := Nat.mul_le_mul_left 4096 tg
    omega
  have time : P*(T+1) ≤ C*(N+1)^f := by
    have := Nat.mul_le_mul pg (Nat.add_le_add_right tg 1)
    omega
  refine ⟨t,ht.trans ?_,space_mono hr space⟩
  have cast : (P : ℝ) * (T+1 : ℕ) ≤ (C*(N+1)^f : ℕ) := by exact_mod_cast time
  exact mul_le_mul_of_nonneg_right cast (by positivity)

#print axioms normalized_charged_run
end SharpETH.Fixed.ConcreteNative
