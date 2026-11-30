import Paper7.OrdinaryMenuCountLiteralEntropy

/-! Choose a width comparable to the Hamiltonian permission core before
either set of input signs is supplied. Count and transcript statements
use the same ordered padded file, including its original fresh-unit list. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.Masked.Comparable
open DefinitionalCNF OrdinaryPermissions CNFCloning OrdinaryMenuPublic OrdinaryMenuCore.Padded
open OrdinaryMenuPermission HCSwitch PermanentEncoding
open scoped Classical

variable {m K:ℕ} (root:Fin (OrdinaryMenuPermission.N m)) (rep:Edge (Full m)→Fin K)
abbrev width:=CountSchedule.chosenWidth root rep 0
abbrev shell:=commonFormula (n:=width root rep) root rep
theorem size_below:CountSchedule.size (OrdinaryMenuPermission.fixed root rep)≤width root rep:=
  (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
theorem size_matches (large:2^(SourceSchedule.cutoff 3)≤CountSchedule.size (OrdinaryMenuPermission.fixed root rep)):
    width root rep=CountSchedule.size (OrdinaryMenuPermission.fixed root rep):=by
  change max (max _ _) 0=_
  rw [max_eq_right large,max_eq_left (Nat.zero_le _)]
variable (vars:Order (Var (n:=width root rep) (K:=K) root)) (ports:Order (Position (shell root rep)))
def named:Named (shell root rep):=⟨vars,ports,CountSchedule.chosen_active root rep 0⟩
variable {P I:Type} (A:P→Type) [∀p,CommRing (A p)] (base:∀p,TruncatedProbeMenu.Base→+*A p)
attribute [local irreducible] named commonFormula
include base in
theorem every_low (B:Fin (2^(width root rep))) (G:Permissions m):
    actualCombined A root rep (named root rep vars ports) B G=fun _ _=>0:=
  (actual_combined_eq A root rep (named root rep vars ports) B G).trans (combined_same A root rep _ base B G)
theorem hamiltonian (G:Permissions m) (loops:∀i,G i i=false):
    ∃one:Fin (2^(width root rep)),one.val=1 ∧
      Nat.card (Model ((named root rep vars ports).file (input root rep one G)))=
        Nat.card (GlobalParityHamiltonianHard.Supported G):=by
  have pos:0<width root rep:=(Nat.two_pow_pos _).trans_le ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _))
  exact ⟨_,rfl,actual_at_one root rep (named root rep vars ports) pos G loops⟩
theorem thresholds (B:Fin (2^(width root rep))):
    Nat.card (Model ((named root rep vars ports).file (input root rep B (successor m))))=B.val:=by
  have loops (i:Fin (OrdinaryMenuPermission.N m)):successor m i i=false:=by
    unfold successor
    apply decide_eq_false
    intro h
    exact (show finRotate (m+2) i≠i by simp) h.symm
  rw [actual_combined_count root rep (named root rep vars ports) B (successor m) loops,cycle_one,Nat.mul_one]
include base in
theorem read_lower (observe:Bank (shell root rep) A→Binary I) (reply:Fin (2^(width root rep))→I→Bool)
    (correct:∀B:Fin (2^(width root rep)),
      (observe (actualCombined A root rep (named root rep vars ports) B (successor m))).result (reply B)=
      Nat.card (Model ((named root rep vars ports).file (input root rep B (successor m))))):
    ∃B:Fin (2^(width root rep)),let cost:=(observe
      (actualCombined A root rep (named root rep vars ports) B (successor m))).reads (reply B)
      width root rep≤cost ∧
      CountSchedule.size ((named root rep vars ports).file (input root rep B (successor m)))≤371496*(cost+1):=by
  have scale:CountSchedule.size (OrdinaryMenuPermission.fixed root rep)≤1*(width root rep+1):=by
    rw [one_mul]
    exact (size_below root rep).trans (Nat.le_succ _)
  exact joint_reads A base root rep (named root rep vars ports) scale observe reply correct
end Paper7.OrdinaryMenuThreshold.Masked.Comparable
#print axioms Paper7.OrdinaryMenuThreshold.Masked.Comparable.size_matches
#print axioms Paper7.OrdinaryMenuThreshold.Masked.Comparable.every_low
#print axioms Paper7.OrdinaryMenuThreshold.Masked.Comparable.hamiltonian
#print axioms Paper7.OrdinaryMenuThreshold.Masked.Comparable.thresholds
#print axioms Paper7.OrdinaryMenuThreshold.Masked.Comparable.read_lower
