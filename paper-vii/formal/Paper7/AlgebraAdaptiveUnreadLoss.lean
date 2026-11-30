import Paper7.AlgebraAdaptiveUnreadCopies
import Paper7.AlgebraPermissionSecretSurvivors

/-! The actual 99-percent surviving owner set retains at least 9 percent
of each originally 10-percent colour.  A single genuine unread representative
per surviving arc consequently has both colour densities at least 8 percent. -/
namespace Paper7.AdaptiveUnreadCopies
open Finset
open scoped Classical BigOperators
variable {E Q : Type} [Fintype E] [DecidableEq E] [Fintype Q] {K : ℕ}

omit [Fintype Q] in
theorem colour_mass (S : Finset (E×Fin K)) (survives : 99*Fintype.card (E×Fin K) ≤ 100*S.card)
    (c : E×Fin K → Bool) (b : Bool)
    (balance : Fintype.card (E×Fin K) ≤ 10*(univ.filter (fun p => c p=b)).card) :
    9*Fintype.card (E×Fin K) ≤ 100*(S.filter (fun p => c p=b)).card := by
  have sub : univ.filter (fun p => c p=b) ⊆ S.filter (fun p => c p=b) ∪ Sᶜ := by
    intro p hp
    by_cases hs : p ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,(mem_filter.mp hp).2⟩)
    · exact mem_union_right _ (mem_compl.mpr hs)
  have lim := (card_le_card sub).trans (card_union_le _ _)
  rw [card_compl] at lim
  have total : S.card ≤ Fintype.card (E×Fin K) := card_le_univ S
  omega

theorem surviving_representatives (S : Finset (E×Fin K)) (positive : 0 < K)
    (survives : 99*Fintype.card (E×Fin K) ≤ 100*S.card)
    (c : Q → E×Fin K → Bool)
    (balance : ∀ q b, Fintype.card (E×Fin K) ≤ 10*(univ.filter (fun p => c q p=b)).card)
    (room : 5000*Fintype.card Q ≤ Fintype.card E) :
    ∃ x : (e : Edges S) → Fin K,
      (∀ e, (e.val,x e) ∈ S) ∧
      ∀ q b, (2:ℚ)*Fintype.card E/25 ≤
        Fintype.card {e : Edges S // c q (e.val,x e)=b} := by
  apply balanced S positive c _ room
  intro q b
  have h := colour_mass S survives (c q) b (balance q b)
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  have casted : (9:ℚ)*(Fintype.card E*K) ≤ 100*(S.filter (fun p => c q p=b)).card := by
    exact_mod_cast h
  linarith only [casted]

variable {V : Type} [Fintype V] [DecidableEq V]
open PermissionSecretTour PermissionSecretThreshold PermissionBundleFrame PermissionEligiblePins

theorem eligible_representatives (arcs : E ≃ Arc V) (s : Frame E K) (B : Finset V)
    (N : ℕ) (large : 2 ≤ N) (positive : 0 < K)
    (vertices : Fintype.card V=N) (pop : Fintype.card E=N*(N-1))
    (reads : scale*(domain s).card ≤ N*(N-1)*K) (reserve : PermissionPureVertices.beta*B.card ≤ 1010*N)
    (c : Q → E×Fin K → Bool)
    (balance : ∀ q b, Fintype.card (E×Fin K) ≤ 10*(univ.filter (fun p => c q p=b)).card)
    (room : 5000*Fintype.card Q ≤ Fintype.card E) :
    ∃ x : (e : Edges (eligible arcs s B)) → Fin K,
      (∀ e, s (e.val,x e)=none ∧ e.val ∉ closed s ∧ e.val ∉ touching arcs B) ∧
      ∀ q b, (2:ℚ)*Fintype.card E/25 ≤
        Fintype.card {e : Edges (eligible arcs s B) // c q (e.val,x e)=b} := by
  obtain ⟨x,hx,hc⟩ := surviving_representatives (eligible arcs s B) positive
    (le_of_lt (surviving arcs s B N large positive vertices pop reads reserve)) c balance room
  exact ⟨x,fun e => (mem_filter.mp (hx e)).2,hc⟩

#print axioms colour_mass
#print axioms surviving_representatives
#print axioms eligible_representatives
end Paper7.AdaptiveUnreadCopies
