import Paper7.AlgebraAdaptiveUnreadBranch
import Paper7.AlgebraAdaptiveUnreadExtension

/-! Actual pure vertices and their numbered loopless arcs, with the original
physical edge names and all surviving unread representatives preserved. -/
namespace Paper7.AdaptivePureArcs
open Finset CopyCuts TourSampling AdaptiveUnreadCopies
  PermissionBundleFrame PermissionPhysicalSecret PermissionEligiblePins
open scoped Classical BigOperators
variable {N K : ℕ}

abbrev Pure (B : Finset (Fin N)) := {v : Fin N // v ∉ B}

noncomputable def vertices (B : Finset (Fin N)) : Fin (Fintype.card (Pure B)) ↪ Fin N :=
  (Fintype.equivFin (Pure B)).symm.toEmbedding.trans (Function.Embedding.subtype _)

noncomputable def arcs (B : Finset (Fin N)) : Arrow (Fin (Fintype.card (Pure B))) ↪ Edge N where
  toFun a := (CopyCuts.arrows N).symm (a.trans (vertices B))
  inj' := by
    intro a b h
    have eq := congrArg (CopyCuts.arrows N) h
    simp only [Equiv.apply_symm_apply] at eq
    apply Function.Embedding.ext
    intro i
    exact (vertices B).injective (congrArg (fun a : Arrow (Fin N) => a i) eq)

theorem pure_card (B : Finset (Fin N)) : Fintype.card (Pure B)=N-B.card := by
  have h : Fintype.card (Pure B)=Fintype.card (Bᶜ : Finset (Fin N)) :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun v => (mem_compl).symm))
  rw [h,Fintype.card_coe,card_compl,Fintype.card_fin]

theorem contained (s : Frame (Edge N) K) (B : Finset (Fin N))
    (e : Edges (eligible (physical N) s B)) : ∃ a, arcs B a=e.val := by
  obtain ⟨j,hj,he⟩ := mem_image.mp e.property
  change j.1=e.val at he
  have unused : e.val ∉ touching (physical N) B := by
    simpa only [he] using (mem_filter.mp hj).2.2.2
  have first : e.val.val.1 ∉ B := by
    intro h
    apply unused
    exact mem_filter.mpr ⟨mem_univ _,Or.inl h⟩
  have second : e.val.val.2 ∉ B := by
    intro h
    apply unused
    exact mem_filter.mpr ⟨mem_univ _,Or.inr h⟩
  let p : Arrow (Pure B) :=
    ⟨fun b => ⟨(CopyCuts.arrows N e.val) b,by cases b;exact first;exact second⟩,
      fun a b h => (CopyCuts.arrows N e.val).injective (congrArg Subtype.val h)⟩
  let a := p.trans (Fintype.equivFin (Pure B)).toEmbedding
  refine ⟨a,?_⟩
  apply (CopyCuts.arrows N).injective
  change (CopyCuts.arrows N) ((CopyCuts.arrows N).symm (a.trans (vertices B))) = _
  rw [Equiv.apply_symm_apply]
  apply Function.Embedding.ext
  intro b
  change ((Fintype.equivFin (Pure B)).symm ((Fintype.equivFin (Pure B)) (p b))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem density {Q : Type} (s : Frame (Edge N) K) (B : Finset (Fin N))
    (c : Q → Edge N×Fin K → Bool) (x : (e : Edges (eligible (physical N) s B)) → Fin K)
    (large : 2 ≤ Fintype.card (Pure B)) (q : Q)
    (mass : ∀ b, (2:ℚ)*(N*(N-1))/25 ≤
      Fintype.card {e : Edges (eligible (physical N) s B) // c q (e.val,x e)=b}) :
    (2:ℚ)/25 ≤ MainAverage.mean (PairBias.bit (extend (eligible (physical N) s B) c x (arcs B) q)) ∧
      MainAverage.mean (PairBias.bit (extend (eligible (physical N) s B) c x (arcs B) q)) ≤ (23:ℚ)/25 := by
  have nlarge : 1 ≤ N := by
    have h := Fintype.card_subtype_le (fun v : Fin N => v ∉ B)
    rw [Fintype.card_fin] at h
    change Fintype.card (Pure B) ≤ N at h
    omega
  have pos : 0 < Fintype.card (Arrow (Fin (Fintype.card (Pure B)))) := by
    simp only [Arrow,Fintype.card_embedding_eq,Fintype.card_bool,Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr large
  have m : ∀ b, (2:ℚ)*Fintype.card (Edge N)/25 ≤
      Fintype.card {e : Edges (eligible (physical N) s B) // c q (e.val,x e)=b} := by
    simpa only [CopyCuts.edge_card,Nat.cast_mul,Nat.cast_sub nlarge,Nat.cast_one] using mass
  exact AdaptiveUnreadCopies.density (eligible (physical N) s B) c x (arcs B) (contained s B) pos q m

#print axioms pure_card
#print axioms contained
#print axioms density
end Paper7.AdaptivePureArcs
