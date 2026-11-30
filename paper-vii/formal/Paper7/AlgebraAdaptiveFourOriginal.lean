import Paper7.AlgebraAdaptiveFourMargins

/-! Full original weak-four-block restriction and common analysis partition,
from only the actual preprocessing budget and its returned balanced owners. -/
namespace Paper7.AdaptiveFourBranch
open Finset CopyCuts AdaptivePureArcs PermissionSecretTour PermissionPureVertices
  PermissionSecretThreshold PermissionBundleFrame PermissionProbeTranscript PermissionPhysicalSecret
  PermissionSecretSurvivors CycleCompletion PermissionSubcubeFactors AnalysisSplit
open scoped Classical BigOperators
variable {N K : ℕ} {Q O : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem original (root : Fin N) (P : Program (Edge N) K O) (positive : 0 < K)
    (reads : ∀ x, scale*(domain (inspect P blank x).1).card ≤ N*(N-1)*K)
    (c : O → Q → Port N K → Bool)
    (balance : ∀ x q b, Fintype.card (Port N K) ≤
      10*(univ.filter (fun p => c (inspect P blank x).2 q p=b)).card)
    (funds : 16000000*(Fintype.card Q)^3 ≤ N) :
    ∃ z : Spanning (Fin N), let hist := online P blank (law (physical N) z)
      ∀ core : Finset (Fin N), 1000*core.card ≤ N →
      ∃ W : Witness hist.1 z (avoided hist.1 z ∪ core) (c hist.2),
      ∃ R : Cube (Index W) (Port N K), ∃ δ : Index W → Bool,
        R.pin=pin W subset_union_left ∧
        (∀ x, inspect P blank (R.inputs x)=hist) ∧
        (∀ x, countCNF root (R.inputs x)=∏ i, ((x i false).toNat+(x i true).toNat)) ∧
        ∀ q, (SourceFourSchedule.margin N (Fintype.card Q):ℚ) ≤
          |BangCore.dot (vec (PermissionSubcubeFactors.owner R (c hist.2) false)
            (PermissionSubcubeFactors.owner R (c hist.2) true) q) (BangCore.bitSign ∘ δ)| := by
  letI : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp positive
  have qp : 0 < Fintype.card Q := Fintype.card_pos
  have ready := SourceFourSchedule.ready qp funds
  have large : 2000 ≤ N := by omega
  have room : 1000000*Fintype.card Q ≤ N := by omega
  obtain ⟨z,_,reserve,_,_,same,_⟩ := PermissionSecretSurvivors.ordinary P positive (by omega) reads
  let hist := online P blank (law (physical N) z)
  change PermissionPureVertices.beta*(avoided hist.1 z).card ≤ 9*N at reserve
  have state : inspect P blank (PermissionBundleFrame.cube hist.1 (fun _ => true))=hist := (same _).1
  have seen : scale*(domain hist.1).card ≤ N*(N-1)*K := by
    have h := reads (PermissionBundleFrame.cube hist.1 (fun _ => true))
    rw [state] at h
    exact h
  have balanced (q : Q) (b : Bool) : Fintype.card (Port N K) ≤
      10*(univ.filter (fun p => c hist.2 q p=b)).card := by
    have h := balance (PermissionBundleFrame.cube hist.1 (fun _ => true)) q b
    rw [state] at h
    exact h
  refine ⟨z,fun core hcore => ?_⟩
  have extra : PermissionPureVertices.beta*core.card ≤ 1000*N := by
    unfold PermissionPureVertices.beta
    nlinarith only [hcore]
  have cap := Nat.mul_le_mul_left PermissionPureVertices.beta (card_union_le (avoided hist.1 z) core)
  rw [Nat.mul_add] at cap
  have lim : PermissionPureVertices.beta*(avoided hist.1 z ∪ core).card ≤ 1010*N := by omega
  obtain ⟨W⟩ := selected hist.1 z (avoided hist.1 z ∪ core) positive large seen lim (c hist.2) balanced room
  obtain ⟨R,pinEq,fixed,models⟩ := cube root P z (avoided hist.1 z ∪ core) (c hist.2) W
    positive (by omega) reserve subset_union_left
  obtain ⟨δ,margin⟩ := orientation W subset_union_left lim funds
  refine ⟨W,R,δ,pinEq,fixed,models,fun q => ?_⟩
  have transfer (b : Bool) : PermissionSubcubeFactors.owner R (c hist.2) b =
      fun q (i : Index W) => c hist.2 q (pin W subset_union_left (i,b)) := by
    funext q i
    exact congrArg (c hist.2 q) (congrFun pinEq (i,b))
  rw [transfer,transfer]
  exact margin q

#print axioms original
end Paper7.AdaptiveFourBranch
