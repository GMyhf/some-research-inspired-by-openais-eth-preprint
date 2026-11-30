import Paper7.OrdinaryMenuPermissionTables
import Paper7.OrdinaryMenuThresholdSize
/-! The binary-query lower bound holds after signed-unit padding and after
adding a comparable fixed permission component. Every binary question,
including its address, may depend on all earlier answers. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold
open NativeNetwork SourceFormula SourceSeats DefinitionalCNF CNFCloning OrdinaryPermissions
open OrdinaryMenuPermission HamiltonianWitness PermanentEncoding HCSwitch HCPermissions
open scoped Classical
variable {n a r h:ℕ}
abbrev fixed (n:ℕ):=formula (fun _:Fin n=>false)
variable (l:Nodes (fixed n)→Word a r) (c:Position (fixed n)→Word a r)
def host (b:Fin n→Bool):Net ℤ:=OrdinaryMenu.graph (h:=h) (sideOwner (fixed n)) l c (signed (fixed n) (formula b))
theorem count_host (b:Fin n→Bool):contraction (host (h:=h) l c b)=(FiniteThreshold.number b:ℤ):=by
  rw [←original b];exact physical (fixed n) (formula b) (incidence _ _) l c
theorem lower {I:Type} (t:Binary I) (reply:Fin (2^n)→I→Bool)
    (correct:∀B,(t.result (reply B):ℤ)=contraction (host (h:=h) l c (FiniteThreshold.digits n B.val))):
    n≤t.depth:=by
  apply t.necessary reply;intro B;have v:=correct B;rw [count_host,FiniteThreshold.number_digits _ _ B.isLt] at v
  rw [each];exact_mod_cast v

theorem rename_shape {X Y:Type} (f:X→Y) (A B:CNF X) (same:incidences A=incidences B):
    incidences (rename f A)=incidences (rename f B):=by
  have mapped:=congrArg (List.map (List.map f)) same
  simpa only [incidences,rename,List.map_map,Function.comp_def] using mapped
theorem joined_shape {X Y:Type} {A A':CNF X} {B B':CNF Y} (u:incidences A=incidences A') (v:incidences B=incidences B'):
    incidences (joined A B)=incidences (joined A' B'):=by
  simpa only [joined,incidences,List.map_append] using congrArg₂ List.append (rename_shape (Sum.inl (β:=Y)) A A' u) (rename_shape (Sum.inr (α:=X)) B B' v)
variable {m K:ℕ} (root:Fin (OrdinaryMenuPermission.N m)) (rep:Edge (Full m)→Fin K)
abbrev common (n:ℕ):=joined (fixed n) (OrdinaryMenuPermission.fixed root rep)
variable (lr:Nodes (common root rep n)→Word a r) (lc:Position (common root rep n)→Word a r)
def combinedHost (B:Fin (2^n)) (G:Fin (OrdinaryMenuPermission.N m)→Fin (OrdinaryMenuPermission.N m)→Bool):Net ℤ:=
  OrdinaryMenu.graph (h:=h) (sideOwner (common root rep n)) lr lc (signed (common root rep n)
    (joined (formula (FiniteThreshold.digits n B.val)) (hard root rep G)))
theorem combined_count (B:Fin (2^n)) (G:Fin (OrdinaryMenuPermission.N m)→Fin (OrdinaryMenuPermission.N m)→Bool)
    (loop:∀i,G i i=false):
    contraction (combinedHost (h:=h) root rep lr lc B G)=(B.val*Nat.card (GlobalParityHamiltonianHard.Supported G):ℕ):=by
  have incidence_:=joined_shape (Y:=_) (incidence (fun _:Fin n=>false) (FiniteThreshold.digits n B.val))
    (same root rep (fun _ _=>false) G)
  calc
    _ = (Nat.card (Model (joined (formula (FiniteThreshold.digits n B.val)) (hard root rep G))):ℤ) :=
      physical (h:=h) _ _ incidence_ lr lc
    _ = _ := by rw [combined,FiniteThreshold.number_digits _ _ B.isLt,←represented root rep _ loop];rfl
end Paper7.OrdinaryMenuThreshold
#print axioms Paper7.OrdinaryMenuThreshold.lower
#print axioms Paper7.OrdinaryMenuThreshold.combined_count
