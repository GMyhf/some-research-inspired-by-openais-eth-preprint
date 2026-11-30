import Paper7.AlgebraBridgeOrdinarySearch

/-! Choose the actual first true cell by a complete ordinary scan.
The existence proof is not a source field: all tests are physically
present in the scanned bank, and its first index is computed. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure FirstTrue extends Search where
  exists_true:∃i,tests i=true

namespace FirstTrue
def raw (p:FirstTrue):Word:=p.toSearch.raw

theorem found (p:FirstTrue):∃i,(List.finRange p.n).find? p.tests=some i:=by
  cases h:(List.finRange p.n).find? p.tests with
  | none=>
    obtain ⟨i,hi⟩:=p.exists_true
    have no:=List.find?_eq_none.mp h i (List.mem_finRange i)
    exact (no hi).elim
  | some i=>exact ⟨i,rfl⟩

def chosen (p:FirstTrue):Fin p.n:=Classical.choose p.found
theorem chosen_eq (p:FirstTrue):(List.finRange p.n).find? p.tests=some p.chosen:=
  Classical.choose_spec p.found
theorem chosen_true (p:FirstTrue):p.tests p.chosen=true:=List.find?_some p.chosen_eq

theorem actual_index (p:FirstTrue):p.toSearch.record p.n=p.chosen.val+1:=by
  unfold Search.record
  rw [Search.complete,p.chosen_eq]
  rfl

theorem original:N raw (fun p=>p.chosen.val):=by
  apply (minus (Search.computed.reindex FirstTrue.toSearch) (const raw 1)).congr
  intro p
  dsimp only [Function.comp_apply]
  rw [p.actual_index,Nat.add_sub_cancel]

theorem forced (p:FirstTrue) (v:Fin p.n) (only:∀i,p.tests i=true→i=v):p.chosen=v:=
  only p.chosen p.chosen_true

end FirstTrue
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.FirstTrue.original
