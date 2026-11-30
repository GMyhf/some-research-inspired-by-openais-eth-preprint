import Paper7.AlgebraPermissionForestContraction
import Paper7.AlgebraPermissionDiracConnectors

/-! Complete every prescribed directed path to one Hamiltonian ring.
Contract compulsory arcs into blocks, choose the original Dirac half-degree cyclic order of
the remaining endpoints, and expand the contractions with exact successors. -/

namespace Paper7.PermissionDiracForest

open Finset Equiv PermissionSecretTour PermissionPureVertices PermissionRepairVertices
  PermissionForestContraction
open CycleCompletion (Spanning)
open scoped Classical

variable {V : Type} [DecidableEq V] (F : Finset (Arc V)) (d : ℕ)

private theorem assemble (n : ℕ) :
    ∀ (X : Type) [Fintype X] [DecidableEq X] (T:Finset X) (g:X→X)
      (entry exit:X↪V) (rank:X→ℕ), T.card=n → Set.InjOn g T →
      (∀ x∈T,rank x<rank (g x)) →
      (∀ x∉T,degree F (exit x)≤d) → (∀ x∉T.image g,degree F (entry x)≤d) →
      T.card+max 3 (4*d+2)≤Fintype.card X →
      ∃ f : Spanning X, (∀ x∈T, f.val x=g x) ∧
        ∀ x∉T, ¬banned F (exit x) (entry (f.val x)) := by
  induction n with
  | zero =>
    intro X _ _ T g entry exit rank size _ _ rows cols room
    obtain rfl := card_eq_zero.mp size
    simp only [card_empty,zero_add] at room
    obtain ⟨f,ok⟩ := PermissionConnectorOrder.dirac_order F entry exit d
      (fun x=>rows x (notMem_empty x)) (fun x=>cols x (by simp))
      ((le_max_left 3 (4*d+2)).trans room) ((le_max_right 3 (4*d+2)).trans room)
    exact ⟨f,by simp,fun x _=>ok x⟩
  | succ n ih =>
    intro X _ _ T g entry exit rank count inj inc rows cols room
    have pos : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨a,ha,hi⟩ := T.exists_max_image rank pos
    let b := g a
    have free : b∉T := fun h=>((inc a ha).not_ge (hi _ h))
    have ne : a≠b := fun h=>free (h ▸ ha)
    let A : Left b := ⟨a,ne⟩
    let U := rest (T:=T) a b
    let h : Left b→Left b := next g a inj ha (show g a=b from rfl)
    let e' := (entryMap b).trans entry
    let x' := (exitMap a b).trans exit
    have fewer : U.card+1=T.card := size a b free ha
    have card : Fintype.card (Left b) = Fintype.card X-1 := CycleCompletion.except_size b
    have nxt (x:Left b) (hx:x∈U) : (h x).val=g x.val := on g a inj ha rfl x hx
    obtain ⟨p,forced,permitted⟩ := ih (Left b) U h e' x' (fun x=>rank x.val) (by omega)
      (injective g a inj ha rfl)
      (fun x hx=>by dsimp only;rw [nxt x hx];exact inc _ ((mem a b _).mp hx).1)
      (fun x hx=>rows _ (free_exit a free x hx))
      (fun x hx=>cols _ (free_entry g a inj ha rfl x hx free)) (by omega)
    obtain ⟨f,fa,fb,untouched⟩ := PermissionUncontract.embed b A (by omega) p
    have outA : A∉U := fun k=>((mem a b A).mp k).2 rfl
    refine ⟨f,?_,?_⟩
    · intro x hx
      by_cases eq : x=a
      · subst x;exact fa
      · have xb : x≠b := fun e=>free (e ▸ hx)
        let z : Left b := ⟨x,xb⟩
        have hz : z∈U := (mem a b _).mpr ⟨hx,eq⟩
        exact (untouched z (fun e=>eq (congrArg Subtype.val e))).trans
          ((congrArg Subtype.val (forced z hz)).trans (nxt z hz))
    · intro x hx
      by_cases eq : x=b
      · subst x
        have ok := permitted A outA
        change ¬banned F (exit (exitMap a b A)) (entry (p.val A).val) at ok
        rw [exit_at a b ne] at ok
        rwa [fb]
      · let z : Left b := ⟨x,eq⟩
        have za : z.val≠a := fun e=>hx ((show x=a from e).symm ▸ ha)
        have absent : z∉U := fun h=>hx ((mem a b _).mp h).1
        have ok := permitted z absent
        change ¬banned F (exit (exitMap a b z)) (entry (p.val z).val) at ok
        rw [exit_other a b z za] at ok
        rwa [untouched z (fun e=>za (congrArg Subtype.val e))]

theorem complete {X : Type} [Fintype X] [DecidableEq X] (T : Finset X) (g : X→X)
    (entry exit:X↪V) (rank:X→ℕ) (inj : Set.InjOn g T) (acyclic : ∀x∈T, rank x<rank (g x))
    (rows : ∀x∉T,degree F (exit x)≤d) (cols : ∀x∉T.image g,degree F (entry x)≤d)
    (room : T.card+max 3 (4*d+2)≤Fintype.card X) :
    ∃ f : Spanning X, (∀x∈T,f.val x=g x) ∧ ∀x∉T, ¬banned F (exit x) (entry (f.val x)) :=
  assemble F d T.card X T g entry exit rank rfl inj acyclic rows cols room

#print axioms complete
end Paper7.PermissionDiracForest
