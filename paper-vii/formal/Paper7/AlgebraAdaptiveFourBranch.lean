import Paper7.AlgebraAdaptiveFourBudget

/-! The original weak four-block choice on an actual returned preprocessing
branch, including its real unread copies, pure arena and forbidden graph. -/
namespace Paper7.AdaptiveFourBranch
open Finset CopyCuts TourSampling AdaptiveUnreadCopies AdaptivePureArcs
  PermissionSecretTour PermissionSecretThreshold PermissionBundleFrame PermissionProbeTranscript
  PermissionPhysicalSecret PermissionEligiblePins PermissionSecretSurvivors CycleCompletion
open scoped Classical BigOperators
variable {N K : ℕ} {Q O : Type} [Fintype Q]

abbrev number (B : Finset (Fin N)) := Fintype.card (Pure B)
abbrev blocks (B : Finset (Fin N)) := number B/4
theorem fit (B : Finset (Fin N)) : 4*blocks B ≤ number B := by dsimp [blocks];omega

structure Witness (s : Frame (Edge N) K) (z : Spanning (Fin N))
    (B : Finset (Fin N)) (c : Q → Port N K → Bool) where
  copy : (e : Edges (eligible (physical N) s B)) → Fin K
  unread : ∀ e, s (e.val,copy e)=none ∧ e.val ∉ closed s ∧ e.val ∉ touching (physical N) B
  permutation : Equiv.Perm (Fin (number B))
  marks : Fin (blocks B) → SourceFourChoices.Choice
  retained : (199:ℚ)*blocks B/200 <
    (AdaptiveFour.kept (fit B) (AdaptivePureArcs.forbidden s z B) permutation).card
  crossing : ∀ q, (3:ℚ)*blocks B/200 < AdaptiveFour.retainedCross (fit B)
    (AdaptivePureArcs.forbidden s z B) (extend (eligible (physical N) s B) c copy (arcs B) q) permutation marks
  safe : ∀ i∈AdaptiveFour.kept (fit B) (AdaptivePureArcs.forbidden s z B) permutation,
    ∀ h : Bool×Fin 3,
      physical N (arcs B ((SourceFourChoices.step h).trans
        (SourceFourChoices.seat (TourSampling.project (SourceFourSpread.actual (fit B) i) permutation))))
        ∉ prohibited s z

theorem selected (s : Frame (Edge N) K) (z : Spanning (Fin N)) (B : Finset (Fin N))
    (positive : 0 < K) (large : 2000 ≤ N)
    (reads : scale*(domain s).card ≤ N*(N-1)*K)
    (reserve : PermissionPureVertices.beta*B.card ≤ 1010*N)
    (c : Q → Port N K → Bool)
    (balance : ∀ q b, Fintype.card (Port N K) ≤ 10*(univ.filter (fun p => c q p=b)).card)
    (room : 1000000*Fintype.card Q ≤ N) : Nonempty (Witness s z B c) := by
  have small : 5000*Fintype.card Q ≤ Fintype.card (Edge N) := by
    rw [edge_card]
    have linear : 5000*Fintype.card Q ≤ N := by omega
    exact linear.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨x,hx,hc⟩ := eligible_representatives (physical N) s B N (by omega) positive
    (Fintype.card_fin _) edge_card reads reserve c balance small
  have counts := pure_size B large reserve
  have mass (q : Q) (b : Bool) : (2:ℚ)*(N*(N-1))/25 ≤
      Fintype.card {e : Edges (eligible (physical N) s B) // c q (e.val,x e)=b} := by
    simpa only [edge_card,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] using hc q b
  have densities (q : Q) := AdaptivePureArcs.density s B c x (by omega) q (mass q)
  have pos : 0 < blocks B := by dsimp [blocks,number];omega
  have budget := sampling_room counts.1 counts.2.1 counts.2.2 pos
    (forbidden_cost s z B positive reads) room
  obtain ⟨σ,m,size,crosses,safe⟩ := AdaptiveFour.original counts.1 pos (fit B)
    (extend (eligible (physical N) s B) c x (arcs B)) densities (AdaptivePureArcs.forbidden s z B) budget
  refine ⟨⟨x,hx,σ,m,size,crosses,?_⟩⟩
  intro i inside h bad
  exact safe i inside h (mem_filter.mpr ⟨mem_univ _,bad⟩)

theorem ordinary (P : Program (Edge N) K O) (positive : 0 < K) (large : 2000 ≤ N)
    (reads : ∀ x, scale*(domain (inspect P blank x).1).card ≤ N*(N-1)*K)
    (c : O → Q → Port N K → Bool)
    (balance : ∀ x q b, Fintype.card (Port N K) ≤
      10*(univ.filter (fun p => c (inspect P blank x).2 q p=b)).card)
    (room : 1000000*Fintype.card Q ≤ N) :
    ∃ z : Spanning (Fin N), let hist := online P blank (law (physical N) z)
      (compelled hist.1 z).card < threshold N ∧
      (∀ e∈prohibited hist.1 z, ¬hit z e) ∧ (∀ e∈compelled hist.1 z, hit z e) ∧
      (∀ target : Edge N → Bool, inspect P blank (cube hist.1 target)=hist ∧
        ∀ e∉closed hist.1, (∀ i, cube hist.1 target (e,i)=true) ↔ target e=true) ∧
      (∀ core : Finset (Fin N), 1000*core.card ≤ N →
        Nonempty (Witness hist.1 z (avoided hist.1 z ∪ core) (c hist.2))) := by
  obtain ⟨z,small,reserve,forbidden,forced,same,_⟩ :=
    PermissionSecretSurvivors.ordinary P positive (by omega) reads
  let hist := online P blank (law (physical N) z)
  change PermissionPureVertices.beta*(avoided hist.1 z).card ≤ 9*N at reserve
  have state : inspect P blank (cube hist.1 (fun _ => true))=hist := (same _).1
  have seen : scale*(domain hist.1).card ≤ N*(N-1)*K := by
    have h := reads (cube hist.1 (fun _ => true))
    rw [state] at h
    exact h
  have balanced (q : Q) (b : Bool) : Fintype.card (Port N K) ≤
      10*(univ.filter (fun p => c hist.2 q p=b)).card := by
    have h := balance (cube hist.1 (fun _ => true)) q b
    rw [state] at h
    exact h
  refine ⟨z,small,forbidden,forced,same,fun core hcore => ?_⟩
  have extra : PermissionPureVertices.beta*core.card ≤ 1000*N := by
    unfold PermissionPureVertices.beta
    nlinarith only [hcore]
  have cap := Nat.mul_le_mul_left PermissionPureVertices.beta (card_union_le (avoided hist.1 z) core)
  rw [Nat.mul_add] at cap
  have lim : PermissionPureVertices.beta*(avoided hist.1 z ∪ core).card ≤ 1010*N := by
    omega
  exact selected hist.1 z (avoided hist.1 z ∪ core) positive large seen lim (c hist.2) balanced room

#print axioms selected
#print axioms ordinary
end Paper7.AdaptiveFourBranch
