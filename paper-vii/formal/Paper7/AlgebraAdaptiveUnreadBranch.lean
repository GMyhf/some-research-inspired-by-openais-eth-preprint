import Paper7.AlgebraAdaptiveUnreadLoss

/-! The same actual preprocessing branch and one unread physical owner
per surviving arc, for every returned family of balanced cuts. -/
namespace Paper7.AdaptiveUnreadCopies
open Finset CopyCuts PermissionSecretTour PermissionSecretThreshold PermissionBundleFrame
  PermissionProbeTranscript PermissionPhysicalSecret PermissionPureVertices PermissionEligiblePins
  PermissionSecretSurvivors CycleCompletion
open scoped Classical BigOperators
variable {N K : ℕ} {Q O : Type} [Fintype Q]

theorem ordinary (P : Program (Edge N) K O) (positive : 0 < K) (many : 4 ≤ N)
    (reads : ∀ x, scale*(domain (inspect P blank x).1).card ≤ N*(N-1)*K)
    (c : O → Q → Port N K → Bool)
    (balance : ∀ x q b, Fintype.card (Port N K) ≤
      10*(univ.filter (fun p => c (inspect P blank x).2 q p=b)).card)
    (room : 5000*Fintype.card Q ≤ N*(N-1)) :
    ∃ z : Spanning (Fin N), let hist := online P blank (law (physical N) z)
      (compelled hist.1 z).card < threshold N ∧
      PermissionPureVertices.beta*(avoided hist.1 z).card ≤ 9*N ∧
      (∀ e∈prohibited hist.1 z, ¬hit z e) ∧ (∀ e∈compelled hist.1 z, hit z e) ∧
      (∀ target : Edge N → Bool, inspect P blank (cube hist.1 target)=hist ∧
        ∀ e∉closed hist.1, (∀ i, cube hist.1 target (e,i)=true) ↔ target e=true) ∧
      (∀ core : Finset (Fin N), 1000*core.card ≤ N →
        let S := eligible (physical N) hist.1 (avoided hist.1 z ∪ core)
        ∃ x : (e : Edges S) → Fin K,
          (∀ e, hist.1 (e.val,x e)=none ∧ e.val ∉ closed hist.1 ∧
            e.val ∉ touching (physical N) (avoided hist.1 z ∪ core)) ∧
          ∀ q b, (2:ℚ)*(N*(N-1))/25 ≤
            Fintype.card {e : Edges S // c hist.2 q (e.val,x e)=b}) := by
  obtain ⟨z,small,reserve,forbidden,forced,same,mass⟩ :=
    PermissionSecretSurvivors.ordinary P positive many reads
  let hist := online P blank (law (physical N) z)
  have balanced (q : Q) (b : Bool) : Fintype.card (Port N K) ≤
      10*(univ.filter (fun p => c hist.2 q p=b)).card := by
    have h := balance (cube hist.1 (fun _ => true)) q b
    have eq := congrArg Prod.snd (same (fun _ => true)).1
    change (inspect P blank (cube hist.1 (fun _ => true))).2=hist.2 at eq
    rw [eq] at h
    exact h
  refine ⟨z,small,reserve,forbidden,forced,same,fun core hcore => ?_⟩
  let S := eligible (physical N) hist.1 (avoided hist.1 z ∪ core)
  obtain ⟨x,hx,hc⟩ := surviving_representatives S positive (mass core hcore).le
    (c hist.2) balanced (by simpa only [edge_card] using room)
  refine ⟨x,fun e => (mem_filter.mp (hx e)).2,fun q b => ?_⟩
  simpa only [edge_card,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] using hc q b

#print axioms ordinary
end Paper7.AdaptiveUnreadCopies
