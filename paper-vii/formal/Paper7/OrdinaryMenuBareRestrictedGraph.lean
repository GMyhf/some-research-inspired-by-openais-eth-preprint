import Paper7.OrdinaryMenuBareFixedQuery
import Paper7.OrdinaryMenuPermissionOriginalGraph

/-! Exactly one predesignated positive permission records each edge of the old graph. Read the full root count and the designated reflected word on the original vertex set. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open LiteralFiles LiteralFiles.Layout LiteralFiles.Layout.RootJob
open NativeDfsControl NativeDfsControl.Files OrdinaryMenuDiagonal
open OrdinaryPermissions HCSwitch HCPermissions GlobalParityHamiltonianPermission
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParitySignedHost.raw HCPermissions.immutable

def restricted (j:PermissionRaw.Job):Prop:=(∀e,j.s (.inl e)=true) ∧ ∀e i, (0 < i.val) → j.s (.inr (e,i))=true
def Correct (K:Files.Word→Bool):Prop:=∀q:Query,restricted q.1.val→K (address_ q)=answer q

theorem original_count (a:Host) (paid:restricted a.val):
    (root a).models=Nat.card (GlobalParityHamiltonianHard.Supported (PermissionRaw.OriginalGraph.graph a.val)):=
  Nat.card_eq_fintype_card.symm.trans (PermissionRaw.OriginalGraph.count a.val paid.1 paid.2)

theorem restricted_matrix {d:ℕ} (G:Fin (d+1)→Fin (d+1)→Bool):
    restricted (PermissionRaw.OriginalGraph.ofGraph G):=by
  constructor
  · intro e
    rfl
  · intro e i pos
    change (if i=(⟨0,PrintedWidths.positive_copies _⟩:Fin (PhysicalCells.printedK (d+1)))
      then gate G e else true)=true
    apply if_neg
    intro eq_
    exact (Nat.ne_of_gt pos) (congrArg Fin.val eq_)

theorem graph_count {d:ℕ} (G:Fin (d+1)→Fin (d+1)→Bool) (diagonal:∀i,G i i=false)
    (live:minimum 3≤lam (PermissionRaw.formula (PermissionRaw.OriginalGraph.ofGraph G))):
    (root ⟨PermissionRaw.OriginalGraph.ofGraph G,live⟩).models=Nat.card (GlobalParityHamiltonianHard.Supported G):=by
  have exact_:=original_count ⟨PermissionRaw.OriginalGraph.ofGraph G,live⟩ (restricted_matrix G)
  exact exact_.trans (congrArg (fun g=>Nat.card (GlobalParityHamiltonianHard.Supported g))
    (PermissionRaw.OriginalGraph.own_matrix G diagonal))

theorem reflected_matrix {d:ℕ} (G:Fin (d+1)→Fin (d+1)→Bool) (diagonal:∀i,G i i=false)
    (k:ℕ) (active:Chronological.dimension d=k+2) (i:Fin (k+2+1)):
    (PermissionRaw.reflected (PermissionRaw.OriginalGraph.ofGraph G) k active).val.testBit i.val=
      (Nat.card (GlobalParityHamiltonianHard.Supported G)).testBit i.val:=by
  have fixed_:=restricted_matrix G
  exact (PermissionRaw.OriginalGraph.reflected_word _ fixed_.1 fixed_.2 k active i).trans
    (congrArg (fun g=>(Nat.card (GlobalParityHamiltonianHard.Supported g)).testBit i.val)
      (PermissionRaw.OriginalGraph.own_matrix G diagonal))

#print axioms original_count
#print axioms restricted_matrix
#print axioms graph_count
#print axioms reflected_matrix
end Paper7.OrdinaryMenuPublic.FixedSigns
