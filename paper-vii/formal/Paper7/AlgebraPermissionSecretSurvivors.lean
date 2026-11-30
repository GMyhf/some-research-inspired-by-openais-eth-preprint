import Paper7.AlgebraPermissionEligiblePins
import Paper7.AlgebraSourcePrice

/-! Assemble the confirmed forbidden graph, reserved vertices and remaining
physical signs on one realizable prepass branch of the original permission CNF. -/

namespace Paper7.PermissionSecretSurvivors

open Finset CopyCuts PermissionSecretTour PermissionSecretThreshold PermissionBundleFrame PermissionProbeTranscript
  PermissionPhysicalSecret PermissionPureVertices PermissionEligiblePins CycleCompletion
open scoped Classical BigOperators

variable {N K : ℕ} {O : Type}

noncomputable def prohibited (s : Frame (Edge N) K) (z : Spanning (Fin N)) :=
  ((closed s).filter (fun e => !(law (physical N) z e))).map (physical N).toEmbedding

noncomputable def compelled (s : Frame (Edge N) K) (z : Spanning (Fin N)) :=
  (positives s (law (physical N) z)).map (physical N).toEmbedding

noncomputable def avoided (s : Frame (Edge N) K) (z : Spanning (Fin N)) :=
  reserved z (bad (prohibited s z) (compelled s z))

theorem signs (s : Frame (Edge N) K) (z : Spanning (Fin N)) :
    (∀ e∈prohibited s z, ¬hit z e) ∧ (∀ e∈compelled s z, hit z e) := by
  constructor
  · intro e h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    have bit := (mem_filter.mp ha).2
    simpa [law] using bit
  · intro e h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    have bit := (mem_filter.mp ha).2
    simpa [law] using bit

theorem occupancy (s : Frame (Edge N) K) (z : Spanning (Fin N)) (n : 0<N) (positive : 0<K)
    (small : (positives s (law (physical N) z)).card < threshold N)
    (used : scale*(domain s).card ≤ N*(N-1)*K) : beta*(avoided s z).card ≤ 9*N := by
  have neg : (prohibited s z).card ≤ (closed s).card := by
    unfold prohibited
    rw [card_map]
    exact card_filter_le ..
  have edge := (Nat.mul_le_mul_left scale (full_count s)).trans used
  rw [←Nat.mul_assoc] at edge
  have prior : scale*(prohibited s z).card ≤ N*(N-1) :=
    (Nat.mul_le_mul_left scale neg).trans (Nat.le_of_mul_le_mul_right edge positive)
  have comp : (compelled s z).card < threshold N := by simpa [compelled] using small
  have lim := bad_bound (prohibited s z) (compelled s z) (by simpa using n) (by simpa using prior) (by simpa using comp)
  rw [Fintype.card_fin] at lim
  have total := Nat.mul_le_mul_left beta (reserved_bound z (bad (prohibited s z) (compelled s z)))
  change beta*(avoided s z).card ≤ _ at total
  exact total.trans ((by ring : beta*(3*(bad (prohibited s z) (compelled s z)).card)
    =3*(beta*(bad (prohibited s z) (compelled s z)).card)).le.trans
      ((Nat.mul_le_mul_left 3 lim).trans_eq (by ring)))

theorem ordinary (P : Program (Edge N) K O) (positive : 0<K) (many : 4≤N)
    (reads : ∀ x, scale*(domain (inspect P blank x).1).card ≤ N*(N-1)*K) :
    ∃ z : Spanning (Fin N), let g := law (physical N) z
      let hist := online P blank g
      (compelled hist.1 z).card < threshold N ∧ beta*(avoided hist.1 z).card ≤ 9*N ∧
      (∀ e∈prohibited hist.1 z, ¬hit z e) ∧ (∀ e∈compelled hist.1 z, hit z e) ∧
      (∀ target : Edge N→Bool, inspect P blank (cube hist.1 target)=hist ∧
        ∀ e∉closed hist.1, (∀ i, cube hist.1 target (e,i)=true) ↔ target e=true) ∧
      (∀ core : Finset (Fin N), 1000*core.card ≤ N →
        99*Fintype.card (Port N K) < 100*(eligible (physical N) hist.1 (avoided hist.1 z ∪ core)).card) := by
  obtain ⟨z,small,_,cubeOk⟩ := PermissionPhysicalSecret.ordinary P positive many reads
  let s := (online P blank (law (physical N) z)).1
  have state := congrArg Prod.fst (cubeOk (fun _=>true)).1
  have seen := reads (cube s (fun _=>true))
  change scale*(domain (inspect P blank (cube (online P blank (law (physical N) z)).1 (fun _=>true))).1).card ≤ _ at seen
  rw [state] at seen
  have lim := occupancy s z (by omega) positive small seen
  refine ⟨z,by simpa [compelled] using small,lim,(signs s z).1,(signs s z).2,cubeOk,?_⟩
  intro core save
  have up := Nat.mul_le_mul_left beta (card_union_le (avoided s z) core)
  have added : beta*core.card ≤ 1000*N := by
    unfold beta
    exact (by ring : 1000000*core.card=1000*(1000*core.card)).le.trans (Nat.mul_le_mul_left 1000 save)
  rw [Nat.mul_add] at up
  have reserve : beta*(avoided s z ∪ core).card ≤ 1010*N := by
    have h := up.trans (Nat.add_le_add lim added)
    omega
  exact surviving (physical N) s (avoided s z ∪ core) N (by omega) positive (Fintype.card_fin _) edge_card seen reserve

#print axioms signs
#print axioms occupancy
#print axioms ordinary

end Paper7.PermissionSecretSurvivors
