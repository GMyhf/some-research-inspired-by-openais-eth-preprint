import Paper7.OrdinaryMenuCountLiteralBank

/-! The counted binary answers belong to a real execution on the same
literal input whose size is measured. The threshold and permission
specializations retain all old signs and the public appended order. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.Masked
open DefinitionalCNF OrdinaryPermissions CNFCloning OrdinaryMenuPublic OrdinaryMenuCore.Padded
open OrdinaryMenuPermission HCSwitch PermanentEncoding
open scoped Classical
attribute [local irreducible] menu thresholdBank thresholdValue commonFormula combinedBank combinedValue HCPermissions.immutable
set_option maxHeartbeats 500000
variable {P I:Type} (A:P→Type) [∀p,CommRing (A p)] (base:∀p,TruncatedProbeMenu.Base→+*A p)
section Threshold
variable {n:ℕ} (S:Named (OrdinaryMenuThreshold.fixed n))
abbrev thresholdInput (n:ℕ) (B:Fin (2^n)):=formula (FiniteThreshold.digits n B.val)
abbrev actualThreshold (B:Fin (2^n)):=S.lowFile (OrdinaryMenuThreshold.degree (fun _:Fin n=>false))
  (OrdinaryMenuThreshold.width (fun _:Fin n=>false)) A (thresholdInput n B) (incidence _ _)
theorem actual_threshold_eq (B:Fin (2^n)):actualThreshold A S B=thresholdBank A S B:=by
  unfold thresholdBank
  exact S.low_eq (OrdinaryMenuThreshold.degree _) (OrdinaryMenuThreshold.width _) A (thresholdInput n B) (incidence _ _)
theorem actual_threshold_count (B:Fin (2^n)):Nat.card (Model (S.file (thresholdInput n B)))=B.val:=
  (S.file_count (thresholdInput n B)).trans (each n B)
include base in
theorem threshold_reads (observe:Bank (OrdinaryMenuThreshold.fixed n) A→Binary I) (reply:Fin (2^n)→I→Bool)
    (correct:∀B:Fin (2^n),(observe (actualThreshold A S B)).result (reply B)=Nat.card (Model (S.file (thresholdInput n B)))):
    ∃B:Fin (2^n),let cost:=(observe (actualThreshold A S B)).reads (reply B)
      n≤cost ∧ CountSchedule.size (S.file (thresholdInput n B))≤370823*(cost+1):=by
  have runs (B:Fin (2^n)):((observe (thresholdBank A S B)).result (reply B):ℤ)=thresholdValue S B:=by
    rw [←actual_threshold_eq A S,correct,actual_threshold_count,threshold_value]
  obtain ⟨B,pay,ext⟩:=threshold_witness A base S observe reply runs
  refine ⟨B,?_⟩
  dsimp only
  rw [actual_threshold_eq A S]
  exact ⟨pay,S.linear_at ext⟩
end Threshold

variable {n m K:ℕ} (root:Fin (OrdinaryMenuPermission.N m)) (rep:Edge (Full m)→Fin K)
  (S:Named (commonFormula (n:=n) (m:=m) (K:=K) root rep))
abbrev actualCombined (B:Fin (2^n)) (G:Permissions m):=
  S.lowFile (jointDegree (n:=n) root rep) (jointWidth (n:=n) root rep) A (input root rep B G) (original_incidence root rep B G)
theorem actual_combined_eq (B:Fin (2^n)) (G:Permissions m):actualCombined A root rep S B G=combinedBank A root rep S B G:=by
  unfold combinedBank
  exact S.low_eq (jointDegree (n:=n) root rep) (jointWidth (n:=n) root rep) A (input root rep B G) (original_incidence root rep B G)
theorem actual_combined_count (B:Fin (2^n)) (G:Permissions m) (loops:∀i,G i i=false):
    Nat.card (Model (S.file (input root rep B G)))=B.val*Nat.card (GlobalParityHamiltonianHard.Supported G):=by
  rw [S.file_count,input,combined,FiniteThreshold.number_digits _ _ B.isLt]
  exact congrArg (B.val*·) (represented root rep G loops)
theorem actual_at_one (pos:0<n) (G:Permissions m) (loops:∀i,G i i=false):
    Nat.card (Model (S.file (input (n:=n) root rep ⟨1,one_lt_pow₀ (by decide:1<2) pos.ne'⟩ G)))=
      Nat.card (GlobalParityHamiltonianHard.Supported G):=by
  rw [actual_combined_count root rep S _ G loops,one_mul]
include base in
theorem joint_reads {C:ℕ} (scale:CountSchedule.size (OrdinaryMenuPermission.fixed root rep)≤C*(n+1))
    (observe:Bank (commonFormula (n:=n) root rep) A→Binary I) (reply:Fin (2^n)→I→Bool)
    (correct:∀B:Fin (2^n),(observe (actualCombined A root rep S B (successor m))).result (reply B)=
      Nat.card (Model (S.file (input root rep B (successor m))))):
    ∃B:Fin (2^n),let cost:=(observe (actualCombined A root rep S B (successor m))).reads (reply B)
      n≤cost ∧ CountSchedule.size (S.file (input root rep B (successor m)))≤(673*(551+C))*(cost+1):=by
  have loops (i:Fin (OrdinaryMenuPermission.N m)):successor m i i=false:=by
    unfold successor
    apply decide_eq_false
    intro eq_
    exact (show finRotate (m+2) i≠i by simp) eq_.symm
  have runs (B:Fin (2^n)):((observe (combinedBank A root rep S B (successor m))).result (reply B):ℤ)=
      combinedValue root rep S B (successor m):=by
    rw [←actual_combined_eq A root rep S,correct,actual_combined_count root rep S _ _ loops,
      cycle_one,Nat.mul_one,combined_value]
  obtain ⟨B,pay,ext⟩:=joint_witness A base root rep S scale observe reply runs
  refine ⟨B,?_⟩
  dsimp only
  rw [actual_combined_eq A root rep S]
  exact ⟨pay,S.linear_at ext⟩
end Paper7.OrdinaryMenuThreshold.Masked
#print axioms Paper7.OrdinaryMenuThreshold.Masked.threshold_reads
#print axioms Paper7.OrdinaryMenuThreshold.Masked.actual_at_one
#print axioms Paper7.OrdinaryMenuThreshold.Masked.joint_reads
