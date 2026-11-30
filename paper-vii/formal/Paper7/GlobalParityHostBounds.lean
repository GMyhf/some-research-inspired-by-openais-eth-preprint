import Paper7.GlobalParitySignedModels

/-! The three-occurrence and three-width verified bounds belong to the
same declared-number instance returned by the ordinary source printer. -/
noncomputable section
namespace Paper7.GlobalParityHostBounds
open DefinitionalCNF OrdinaryPermissions CNFCloning PermanentEncoding HCSwitch
open GlobalParityCompleteHost GlobalParitySignedModels GlobalParityOrderedModels
open scoped Classical
def Ready {n:ℕ} (F:CNF (Fin n)):Prop:=(∀v,Fintype.card (Fiber F v)≤3) ∧ (∀c∈F,c.length≤3) ∧
  Function.Surjective (owner F) ∧ n≤(PermissionIndexedFile.write F).length
theorem general {V:Type} [Fintype V] [DecidableEq V] (A:CNF V) (names:V≃Fin t) (d K:ℕ)
    (pick_:Pin (Edge (loopless (d+1))) K→V) (s:Pin (Edge (loopless (d+1))) K→Bool)
    (th:∀c∈GlobalParitySignedHost.raw A names d K pick_ s,c.length≤3):Ready (encoded A names d K pick_ s):=
  ⟨small _,narrow _ th,full _,charged _⟩
theorem formed (d K:ℕ) (s:Pin (Edge (loopless (d+1))) K→Bool):Ready (form d (w d) K s):=
  general (GlobalParityHostTruthIdentity.F d (w d)) (GlobalParityHostTruthIdentity.id_ d (w d)) d K (picked d (w d) K) s (width_ d K s)
#print axioms formed
end Paper7.GlobalParityHostBounds
end
