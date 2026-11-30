import Paper7.OrdinaryMenuPermissionCloneChart
import Paper7.OrdinaryMenuLiteralShape

/-! Every assignment of permission signs gives the same public endpoint
bank to the root optimizer. The recorded words and each chosen label
agree literally at the original indices. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.PermissionDirectory
open DefinitionalCNF OrdinaryPermissions GlobalParityCompleteHost
open PermanentEncoding HCSwitch LiteralFiles
open scoped Classical

abbrev signs (d k : ℕ) := Pin (Edge (loopless (d+1))) k → Bool
def host (d k : ℕ) (s : signs d k) : Formula :=
  ⟨PermissionDiagonalOrder.total (base d (Nat.clog 2 (d+1)) k s),form d (Nat.clog 2 (d+1)) k s,(GlobalParityHostBounds.formed d k s).2.1⟩

private theorem numbered (p:Formula):Shape.table p=incidences (rename Fin.val p.F):=by
  simp only [Shape.table,incidences,rename,List.map_map,Function.comp_def]

attribute [local irreducible] form GlobalParitySignedHost.raw PermissionDiagonalOrder.total

theorem same (d k : ℕ) (s t : signs d k) :
    (host d k s).n=(host d k t).n ∧ Shape.table (host d k s)=Shape.table (host d k t) := by
  obtain ⟨count_,inc⟩ := PermissionCloneChart.literal d (Nat.clog 2 (d+1)) k s t
  exact ⟨count_,(numbered (host d k s)).trans (inc.trans (numbered (host d k t)).symm)⟩

theorem graph (d k : ℕ) (s t : signs d k) : old (host d k s)=old (host d k t) := by
  obtain ⟨n,rows⟩ := same d k s t
  exact Shape.graph _ _ n rows

theorem original_files (d k : ℕ) (s t : signs d k) :
    (old (host d k s)).raw=(old (host d k t)).raw ∧
    (old (host d k s)).measured=(old (host d k t)).measured ∧
    Shape.image (old (host d k s))=Shape.image (old (host d k t)) ∧
    Shape.chosen (old (host d k s))=Shape.chosen (old (host d k t)) := by
  obtain ⟨n,rows⟩ := same d k s t
  exact Shape.directory _ _ n rows

end Paper7.OrdinaryMenuPublic.PermissionDirectory
#print axioms Paper7.OrdinaryMenuPublic.PermissionDirectory.graph
#print axioms Paper7.OrdinaryMenuPublic.PermissionDirectory.original_files
