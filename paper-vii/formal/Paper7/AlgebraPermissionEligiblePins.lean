import Paper7.AlgebraPermissionPureVertices

/-! The actual remaining owner set after deleting read signs, completed
bundles and all arcs touching the reserved vertices. The quantitative bound
allows the additional reserve for the counting core. -/

namespace Paper7.PermissionEligiblePins

open Finset PermissionSecretTour PermissionSecretThreshold PermissionBundleFrame PermissionPureVertices
open scoped Classical BigOperators

variable {E V : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {K : ℕ}
  (arcs : E ≃ Arc V)

def touching (B : Finset V) := univ.filter (fun e : E => (arcs e).val.1 ∈ B ∨ (arcs e).val.2 ∈ B)

omit [DecidableEq E] in
theorem touched (B : Finset V) : (touching arcs B).card ≤ 2*B.card*Fintype.card V := by
  let W : Finset (V×V) := B ×ˢ univ ∪ univ ×ˢ B
  let embed (e : touching arcs B) : W :=
    ⟨(arcs e.val).val,by simpa [W] using (mem_filter.mp e.property).2⟩
  have inj : Function.Injective embed := fun a b h => Subtype.ext
    (arcs.injective (Subtype.ext (congrArg (fun t : W=>t.val) h)))
  have lim := Fintype.card_le_of_injective embed inj
  rw [Fintype.card_coe,Fintype.card_coe] at lim
  apply lim.trans
  apply (card_union_le ..).trans
  simp only [card_product,card_univ]
  exact (by ring : B.card*Fintype.card V+Fintype.card V*B.card=2*B.card*Fintype.card V).le

def eligible (s : Frame E K) (B : Finset V) := univ.filter (fun p : E×Fin K =>
  s p=none ∧ p.1 ∉ closed s ∧ p.1 ∉ touching arcs B)

theorem damage (s : Frame E K) (B : Finset V) :
    Fintype.card (E×Fin K) - (eligible arcs s B).card ≤
      (domain s).card + (closed s).card*K + 2*B.card*Fintype.card V*K := by
  let C := (closed s) ×ˢ (univ : Finset (Fin K))
  let D := (touching arcs B) ×ˢ (univ : Finset (Fin K))
  have sub : (eligible arcs s B)ᶜ ⊆ domain s ∪ C ∪ D := by
    intro p lost
    by_cases h : s p=none
    · by_cases cl : p.1∈closed s
      · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨cl,mem_univ _⟩))
      · have tc : p.1∈touching arcs B := by
          by_contra away
          exact (mem_compl.mp lost) (mem_filter.mpr ⟨mem_univ _,h,cl,away⟩)
        exact mem_union_right _ (mem_product.mpr ⟨tc,mem_univ _⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Option.isSome_iff_ne_none.mpr h⟩))
  rw [←card_compl]
  have bound := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  simp only [C,D,card_product,card_univ,Fintype.card_fin] at bound
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right K (touched arcs B)) _)

theorem surviving (s : Frame E K) (B : Finset V) (N : ℕ) (large : 2 ≤ N) (positive : 0<K)
    (vertices : Fintype.card V=N) (pop : Fintype.card E=N*(N-1))
    (reads : scale*(domain s).card ≤ N*(N-1)*K) (reserve : beta*B.card ≤ 1010*N) :
    99*Fintype.card (E×Fin K) < 100*(eligible arcs s B).card := by
  let P := N*(N-1)*K
  have cardinal : Fintype.card (E×Fin K)=P := by simp [P,pop]
  have d := damage arcs s B
  rw [cardinal,vertices] at d
  have one := full_count s
  have few : 2000*(domain s).card ≤ P := by
    apply le_trans _ reads
    exact Nat.mul_le_mul_right _ (by norm_num [scale])
  have less : 250*B.card ≤ N-1 := by
    unfold beta at reserve
    omega
  have small : 250*(B.card*N*K) ≤ P := calc
    _ = (250*B.card)*N*K := by ring
    _ ≤ (N-1)*N*K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ less)
    _ = _ := by dsimp [P];ring
  have pos : 0<P := by dsimp [P];exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) positive
  have cost : 2*B.card*N*K = 2*(B.card*N*K) := by ring
  rw [cost] at d
  rw [cardinal]
  omega

#print axioms touched
#print axioms damage
#print axioms surviving

end Paper7.PermissionEligiblePins
