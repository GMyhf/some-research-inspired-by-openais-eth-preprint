import Paper7.OrdinaryMenuBareRestrictedGraph
import Paper7.OrdinaryMenuMatrixDecision

/-! The designated lowest bit decides existence on every zero-or-one raw permission job. A graph at its own original vertex order gives the same decision for its actual unrooted tours. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open DefinitionalCNF OrdinaryPermissions OrdinaryMenuPublic OrdinaryMenuPublic.FixedSigns GlobalParityHamiltonianHard
open scoped Classical
private theorem zero_one {A:Type} [Finite A] (atMost:Nat.card A≤1):
    (Nat.card A).testBit 0=true ↔ Nonempty A:=by
  by_cases yes:Nonempty A
  · have pos:=Nat.card_pos_iff.mpr (show Nonempty A ∧ Finite A from ⟨yes,inferInstance⟩)
    have one:Nat.card A=1:=by omega
    rw [one];exact ⟨fun _=>yes,fun _=>by decide⟩
  · have zero:Nat.card A=0:=by by_contra h;exact yes (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
    rw [zero];exact ⟨fun h=>by contradiction,fun h=>(yes h).elim⟩

theorem actual_digits (j:Job) (k:ℕ) (a:Chronological.dimension j.d=k+2) (i:Fin (k+2+1)):
    (reflected j k a).val.testBit i.val=(Nat.card (model (formula j).F)).testBit i.val:=by
  let H:=pairGeometry j.d k a
  have digit:=H.postedDigits (surface j) (same_incidence j k a) (Fintype.card (Fin (Chronological.shape j.d).n)+H.units) i
  exact digit.trans (congrArg (fun n:ℕ=>n.testBit i.val) (actual_count j))

theorem actual_unique (j:Job) (k:ℕ) (a:Chronological.dimension j.d=k+2) (atMost:Nat.card (model (formula j).F)≤1):
    (reflected j k a).val.testBit 0=true ↔ Nonempty (model (formula j).F):=by
  have digit:(reflected j k a).val.testBit 0=(Nat.card (model (formula j).F)).testBit 0:=actual_digits j k a ⟨0,by omega⟩
  rw [digit];exact zero_one atMost

theorem graph_unique {d:ℕ} (G:Fin (d+1)→Fin (d+1)→Bool) (diag:∀i,G i i=false)
    (k:ℕ) (a:Chronological.dimension d=k+2) (atMost:Nat.card (Supported G)≤1):
    (reflected (OriginalGraph.ofGraph G) k a).val.testBit 0=true ↔ Nonempty (Supported G):=by
  have digit:(reflected (OriginalGraph.ofGraph G) k a).val.testBit 0=(Nat.card (Supported G)).testBit 0:=reflected_matrix G diag k a ⟨0,by omega⟩
  rw [digit];exact zero_one atMost
#print axioms actual_unique
#print axioms graph_unique
end Paper7.OrdinaryMenuDiagonal.PermissionRaw
