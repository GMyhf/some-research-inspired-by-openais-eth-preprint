import Paper7.AlgebraPermissionUniversalLayout
import Paper7.AlgebraPermissionUniversalSchedule
import Paper7.CNFCloningOccurrences

/-! The actual independently owned columns and occupied packets satisfy
the signed-height inequalities. The usual parsimonious bounded-
occurrence preprocessing has a positive number of occurrences at every
declared variable, including input variables that were initially unused. -/
namespace Paper7.PermissionUniversalSize
open SourceSeats SubdivisionSpin PermissionUniversalLayout PermissionUniversalSchedule
  DefinitionalCNF CNFCloning
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {E V R:Type} [Fintype E] [Fintype V] [CommRing R] {k r b:ℕ}
variable (γ:Word (k+2) r) (copies:E×Bool ↪ Copies b)
variable (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)

theorem all_columns:2*Fintype.card (Netw γ copies own T).W=Fintype.card (Seat (k+2) r b):=by
  rw [←Fintype.card_congr (PermissionUniversalSeats.positions γ copies)]
  change 2*Fintype.card (E⊕PermissionUniversalSeats.Units γ copies)=
    Fintype.card ((E×Bool)⊕(PermissionUniversalSeats.Units γ copies×Bool))
  simp [Fintype.card_prod];ring

theorem group_columns (g:Fin r):2*Fintype.card (Owned (packing γ copies own T) (groups γ copies own T) g)≤
    Fintype.card (Seat (k+2) r b):=by
  rw [←all_columns γ copies own T];apply Nat.mul_le_mul_left
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

include γ copies in
theorem packets:2*Fintype.card E*2^(k+2)≤Fintype.card (Seat (k+2) r b):=by
  have card:=Fintype.card_le_of_embedding (PermissionUniversalSeats.injection γ copies)
  rw [Fintype.card_prod,Fintype.card_bool] at card
  change _≤Fintype.card (Page (k+2) r b×Slot (k+2));rw [Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_comm 2 (Fintype.card E)];exact Nat.mul_le_mul_right _ card

noncomputable def allocate {a h:ℕ} (fit:2*Fintype.card E≤Fintype.card (Copies (PermissionUniversalSchedule.copies a h))):
    E×Bool ↪ Copies (PermissionUniversalSchedule.copies a h):=
  (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb (by simpa [Nat.mul_comm] using fit)).trans (Fintype.equivFin _).symm.toEmbedding)

theorem positive_occ {X:Type} [Fintype X] [DecidableEq X] (F:CNF X):Function.Surjective (owner (encode F)):=by
  classical
  intro v
  have mem:[(v,false),(next F v,true)]∈encode F:=by
    apply List.mem_append_right _;apply List.mem_ofFn.mpr
    exact ⟨Fintype.equivFin _ v,by rw [Equiv.symm_apply_apply]⟩
  obtain ⟨i,hi,he⟩:=List.getElem_of_mem mem
  let j:Fin (encode F)[i].length:=⟨0,by simp [he]⟩
  refine ⟨⟨⟨i,hi⟩,j⟩,?_⟩
  change ((encode F)[i][0]'j.isLt).1=v
  simp [he]

#print axioms all_columns
#print axioms group_columns
#print axioms packets
#print axioms positive_occ
end Paper7.PermissionUniversalSize
