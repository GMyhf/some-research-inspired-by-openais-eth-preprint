import Paper7.AlgebraAdaptiveFourOriginal
import Paper7.AlgebraPermissionAdaptiveWitness

/-! Price the actual original weak-four-block subcube.  Scalar lists and
coefficients may vary with the whole preprocessing transcript. -/
namespace Paper7.AdaptiveFourBranch
open Finset CopyCuts PermissionBundleFrame PermissionProbeTranscript PermissionSecretTour
  PermissionSecretThreshold PermissionPhysicalSecret CycleCompletion PermissionSubcubeFactors
open scoped Classical BigOperators
variable {N K : ℕ} {Q O R L F : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  [CommRing R] [Field L] [Field F]

theorem price (root : Fin N) (P : Program (Edge N) K O) (positive : 0 < K)
    (reads : ∀ x, scale*(domain (inspect P blank x).1).card ≤ N*(N-1)*K)
    (c : O → Q → Port N K → Bool)
    (balance : ∀ x q b, Fintype.card (Port N K) ≤
      10*(univ.filter (fun p => c (inspect P blank x).2 q p=b)).card)
    (funds : 16000000*(Fintype.card Q)^3 ≤ N)
    (T : Frame (Edge N) K×O → Type) [∀ hist, Fintype (T hist)]
    (φ : R →+* L) (ψ : R →+* F) (inj : Function.Injective φ)
    (out : (Port N K → Bool) → R) (terms : (hist : Frame (Edge N) K×O) → T hist → Term (c hist.2) L)
    (row : ∀ x, φ (out x)=∑ t : T (inspect P blank x),
      work (c (inspect P blank x).2) (terms (inspect P blank x) t) x) :
    ∃ z : Spanning (Fin N), let hist := online P blank (law (physical N) z)
      ∃ k ≤ N/4,
      (((2:F)=0) → (∀ x, ψ (out x)=(countCNF root x:F)) →
        2^(SourceFourSchedule.margin N (Fintype.card Q)) ≤ Fintype.card (T hist)) ∧
      ((∀ x, countCNF root x ≤ 1 → ψ (out x)=(countCNF root x:F)) →
        2^(SourceFourSchedule.margin N (Fintype.card Q)) ≤ (k+1)*Fintype.card (T hist)) := by
  obtain ⟨z,all⟩ := original root P positive reads c balance funds
  let hist := online P blank (law (physical N) z)
  obtain ⟨W,S,δ,_,fixed,models,margin⟩ := all ∅ (by simp)
  let d := SourceFourSchedule.margin N (Fintype.card Q)
  let k := Fintype.card (Index W)
  have width : d ≤ Fintype.card (Index W) := by
    let q : Q := Classical.arbitrary Q
    have h := (margin q).trans (PermissionAdaptiveWitness.dot_bound
      (PermissionSubcubeFactors.owner S (c hist.2) false) (PermissionSubcubeFactors.owner S (c hist.2) true) δ q)
    exact_mod_cast h
  have rows (b : Index W → Bool → Bool) : φ (out (S.inputs b))=
      ∑ t : T hist, work (c hist.2) (terms hist t) (S.inputs b) := by
    have h := row (S.inputs b)
    rw [fixed b] at h
    exact h
  have proof := PermissionSubcubeFactors.original S δ (fun _ => d) margin root models
    φ ψ inj out (terms hist) rows (fun _ => width)
  have sumValue : (∑ _t : T hist, 1/(2:ℚ)^d)=Fintype.card (T hist)/(2:ℚ)^d := by
    simp [nsmul_eq_mul,div_eq_mul_inv]
  have dp : (0:ℚ) < 2^d := by positivity
  refine ⟨z,k,cardinal W,?_,?_⟩
  · intro two correct
    have h := proof.1 two (fun b => correct (S.inputs b))
    change 1 ≤ ∑ _t : T hist, 1/(2:ℚ)^d at h
    rw [sumValue] at h
    have bound := (le_div_iff₀ dp).mp h
    exact_mod_cast (show (2:ℚ)^d ≤ Fintype.card (T hist) by simpa only [one_mul] using bound)
  · intro correct
    have h := proof.2 (fun b => correct (S.inputs b))
    change (k.choose (k/2):ℚ)/(2:ℚ)^k ≤ ∑ _t : T hist, 1/(2:ℚ)^d at h
    rw [sumValue] at h
    have middle : (2:ℚ)^k ≤ (k+1)*(k.choose (k/2):ℚ) := by exact_mod_cast DecisionMinor.middle k
    have base : (1:ℚ)/(k+1) ≤ (k.choose (k/2):ℚ)/(2:ℚ)^k := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [middle]
    have bound := (div_le_div_iff₀ (by positivity : (0:ℚ) < k+1) dp).mp (base.trans h)
    have result : (2:ℚ)^d ≤ (k+1)*Fintype.card (T hist) := by nlinarith only [bound]
    exact_mod_cast result

#print axioms price
end Paper7.AdaptiveFourBranch
