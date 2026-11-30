import Paper7.OrdinaryMenuRealQueries
import Paper7.OrdinaryMenuCountFamily
import Paper7.OrdinaryMenuLiteralSignedSize

/-! The input that actually incurs the information cost is a literal
file of the asserted linear size. Its fresh coordinates agree across
all signs, including on the combined Hamiltonian family. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.Masked
open SourceSeats SourceFormula OrdinaryMenuPermission HCSwitch PermanentEncoding
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuPublic OrdinaryMenuCore.Padded
open scoped Classical
def LinearAt {X:Type} [Fintype X] (F G:CNF X) (cost C:ℕ) (S:Named F):Prop:=
  let row:=NamedD.oldLabel F S.vars S.ports (CountSchedule.dim F)
  let col:=NamedD.subdivisionLabel F S.vars S.ports (CountSchedule.dim F)
  ∀{k:ℕ}(nm:Fin k≃OrdinaryMenuCore.Padded.Additional (h:=CountSchedule.batches F) F row col),
    let signs:=OrdinaryMenuCore.Padded.fixed (a:=CountSchedule.dim F) (r:=64) (h:=CountSchedule.batches F) F row col nm
    CountSchedule.size (X:=X⊕Fin k) (OrdinaryMenuCore.Padded.host (X:=X) (k:=k) G signs)≤C*(cost+1)
private theorem measured {X:Type} [Fintype X] [DecidableEq X] (F G:CNF X) (S:Named F)
    (same:OrdinaryPermissions.incidences F=OrdinaryPermissions.incidences G)
    (degree:∀v,occurrences F v≤3) (width:∀c∈F,c.length≤3) {n cost C:ℕ}
    (upper:CountSchedule.addedSize F≤C*(n+1)) (paid:n≤cost):LinearAt F G cost C S:=by
  unfold LinearAt
  dsimp only
  intro k nm
  rw [CountSchedule.signed_actual_size F S.vars S.ports S.large degree width nm G same]
  exact upper.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right paid 1))
variable {P I:Type} (A:P→Type) [∀p,CommRing (A p)] (base:∀p,TruncatedProbeMenu.Base→+*A p)
attribute [local irreducible] menu thresholdBank thresholdValue commonFormula combinedBank combinedValue LinearAt
section Threshold
variable {n:ℕ} (S:Named (OrdinaryMenuThreshold.fixed n))
local notation "T₀" => thresholdBank A S
include base in
theorem threshold_witness (observe:Bank (OrdinaryMenuThreshold.fixed n) A→Binary I)
    (reply:Fin (2^n)→I→Bool)
    (correct:∀B:Fin (2^n),((observe (T₀ B)).result (reply B):ℤ)=thresholdValue S B):
    ∃B:Fin (2^n),let cost:=(observe (T₀ B)).reads (reply B)
      n≤cost ∧ LinearAt (OrdinaryMenuThreshold.fixed n) (formula (FiniteThreshold.digits n B.val)) cost 370823 S:=by
  obtain ⟨B,paid⟩:=some_threshold A base S observe reply correct
  exact ⟨B,paid,measured _ _ S (incidence _ _) (OrdinaryMenuThreshold.degree _) (OrdinaryMenuThreshold.width _)
    (CountSchedule.comparator_size n).2 paid⟩
end Threshold
variable {n m K:ℕ} (root:Fin (OrdinaryMenuPermission.N m)) (rep:Edge (Full m)→Fin K)
  (S:Named (commonFormula (n:=n) (m:=m) (K:=K) root rep))
local notation "shape₀" => commonFormula (n:=n) (m:=m) (K:=K) root rep
local notation "T₁" => combinedBank (n:=n) (m:=m) (K:=K) A root rep S
theorem original_incidence (B:Fin (2^n)) (G:Permissions m):
    OrdinaryPermissions.incidences shape₀=OrdinaryPermissions.incidences (input (n:=n) (m:=m) (K:=K) root rep B G):=by
  rw [common_formula]
  exact joined_shape (incidence (fun _:Fin n=>false) (FiniteThreshold.digits n B.val))
    (OrdinaryMenuPermission.same root rep (fun _ _=>false) G)
include base in
theorem joint_witness {C:ℕ} (comparable:CountSchedule.size (OrdinaryMenuPermission.fixed root rep)≤C*(n+1))
    (observe:Bank shape₀ A→Binary I) (reply:Fin (2^n)→I→Bool)
    (correct:∀B:Fin (2^n),((observe (T₁ B (successor m))).result (reply B):ℤ)=
      combinedValue (n:=n) (m:=m) (K:=K) root rep S B (successor m)):
    ∃B:Fin (2^n),let cost:=(observe (T₁ B (successor m))).reads (reply B)
      n≤cost ∧ LinearAt shape₀ (input (n:=n) (m:=m) (K:=K) root rep B (successor m)) cost (673*(551+C)) S:=by
  obtain ⟨B,paid⟩:=some_joint A base root rep S observe reply correct
  have bound:CountSchedule.addedSize shape₀≤673*(551+C)*(n+1):=by
    rw [common_formula]
    exact (CountSchedule.common_size root rep n comparable).2
  exact ⟨B,paid,measured _ _ S (original_incidence root rep B (successor m)) (jointDegree root rep)
    (jointWidth root rep) bound paid⟩
end Paper7.OrdinaryMenuThreshold.Masked
#print axioms Paper7.OrdinaryMenuThreshold.Masked.threshold_witness
#print axioms Paper7.OrdinaryMenuThreshold.Masked.joint_witness
