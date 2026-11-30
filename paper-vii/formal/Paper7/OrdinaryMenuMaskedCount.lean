import Paper7.OrdinaryMenuOrdinalObservations
import Paper7.OrdinaryMenuCountIncidence

/-! All the independently declared coefficient rings and all low menu
coordinates can be supplied for free. On the public named packing they
still select one common adaptive binary tree for every threshold and
every allowed graph. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.Masked
open NativeNetwork SourceFormula SourceSeats DefinitionalCNF CNFCloning OrdinaryPermissions
open OrdinaryMenuPermission HamiltonianWitness PermanentEncoding HCSwitch HCPermissions
open OrdinaryMenuPublic OrdinaryMenuCore.Padded
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] (S : CNF X) (vars : Order X)
  (ports : Order (Position S)) (big : SourceSchedule.cutoff 3≤CountSchedule.level S)
  (deg : ∀x,occurrences S x≤3) (wid : ∀c∈S,c.length≤3)
  {P : Type} (A : P→Type) [∀p,CommRing (A p)]
section ObservationDefinitions
local notation "a" => CountSchedule.dim S
local notation "h" => CountSchedule.batches S
local notation "l" => NamedD.oldLabel S vars ports a
local notation "c" => NamedD.subdivisionLabel S vars ports a
abbrev Bank := (p : P)→Observations.View a h (A p)
def menu (file : CNF X) : Bank S A := fun p=>
  Observations.low (sideOwner S) l c ports (CountSchedule.active S big).1
    (CountSchedule.fits S big vars ports deg wid) (signed (A:=A p) S file)
theorem same (file : CNF X) (base : ∀p,TruncatedProbeMenu.Base →+* A p) :
    menu S vars ports big deg wid A file = fun _ _=>0 := by
  funext p
  exact Observations.all_zero (sideOwner S) l c ports (CountSchedule.active S big).1
    (CountSchedule.fits S big vars ports deg wid) (signed S file) (base p)
end ObservationDefinitions

attribute [local irreducible] menu NamedD.oldLabel NamedD.subdivisionLabel OrdinaryMenuThreshold.formula OrdinaryMenuThreshold.joined
  OrdinaryMenuThreshold.source HCPermissions.immutable
set_option maxHeartbeats 550000
structure Named {X : Type} [Fintype X] (F:CNF X) where
  vars : Order X
  ports : Order (Position F)
  large : SourceSchedule.cutoff 3≤CountSchedule.level F

section Threshold
variable {w : ℕ} (schedule:Named (OrdinaryMenuThreshold.fixed w))
local notation "Sₜ" => OrdinaryMenuThreshold.fixed w
local notation "rowₜ" => NamedD.oldLabel Sₜ schedule.vars schedule.ports (CountSchedule.dim Sₜ)
local notation "colₜ" => NamedD.subdivisionLabel Sₜ schedule.vars schedule.ports (CountSchedule.dim Sₜ)
def thresholdBank (B:Fin (2^w)) : Bank (OrdinaryMenuThreshold.fixed w) A :=
  menu (X:=CNFCloning.Clone (source w)) Sₜ schedule.vars schedule.ports schedule.large
    (OrdinaryMenuThreshold.degree (fun _:Fin w=>false)) (OrdinaryMenuThreshold.width (fun _:Fin w=>false))
    A (formula (FiniteThreshold.digits w B.val))
#print axioms thresholdBank
theorem threshold_same (base:∀p,TruncatedProbeMenu.Base →+* A p) (B:Fin (2^w)) :
    thresholdBank A schedule B=fun _ _=>0 :=
  same (X:=CNFCloning.Clone (source w)) Sₜ schedule.vars schedule.ports schedule.large
    (OrdinaryMenuThreshold.degree (fun _:Fin w=>false)) (OrdinaryMenuThreshold.width (fun _:Fin w=>false))
    A (formula (FiniteThreshold.digits w B.val)) base
def thresholdValue (B:Fin (2^w)) : ℤ := contraction (OrdinaryMenuThreshold.host (n:=w)
  (a:=CountSchedule.dim Sₜ) (r:=64) (h:=CountSchedule.batches Sₜ) rowₜ colₜ (FiniteThreshold.digits w B.val))
theorem threshold_value (B:Fin (2^w)) : thresholdValue schedule B=(B.val:ℤ) := by
  unfold thresholdValue
  rw [OrdinaryMenuThreshold.count_host,FiniteThreshold.number_digits _ _ B.isLt]
attribute [local irreducible] thresholdBank thresholdValue
theorem threshold_lower {I : Type} (base : ∀p,TruncatedProbeMenu.Base →+* A p)
    (observe : Bank Sₜ A→Binary I) (reply : Fin (2^w)→I→Bool)
    (correct : ∀B:Fin (2^w),((observe (thresholdBank (w:=w) A schedule B)).result (reply B):ℤ)=
      thresholdValue (w:=w) schedule B) : w≤(observe (fun _ _=>0)).depth := by
  apply Binary.necessary (n:=w) _ reply
  intro B
  have view:=threshold_same (w:=w) A schedule base B
  have actual:=correct B
  rw [view,threshold_value] at actual
  rw [each]
  exact Int.ofNat_inj.mp actual
end Threshold

variable {n m K : ℕ} (root : Fin (OrdinaryMenuPermission.N m)) (rep : Edge (Full m)→Fin K)
abbrev Var := CNFCloning.Clone (source n)⊕PermissionFileBounds.Name root K
def commonFormula : CNF (Var (n:=n) (m:=m) (K:=K) root) := common root rep n
theorem common_formula : commonFormula (n:=n) (m:=m) (K:=K) root rep=common root rep n := rfl
variable (schedule:Named (commonFormula (n:=n) (m:=m) (K:=K) root rep))
local notation "S₀" => commonFormula (n:=n) (m:=m) (K:=K) root rep
local notation "L" => NamedD.oldLabel S₀ schedule.vars schedule.ports (CountSchedule.dim S₀)
local notation "C" => NamedD.subdivisionLabel S₀ schedule.vars schedule.ports (CountSchedule.dim S₀)
abbrev Permissions (m:ℕ) := Fin (OrdinaryMenuPermission.N m)→Fin (OrdinaryMenuPermission.N m)→Bool
def input (B : Fin (2^n)) (G : Permissions m) : CNF (Var (n:=n) (m:=m) (K:=K) root) :=
  joined (formula (FiniteThreshold.digits n B.val)) (hard (n:=m) (K:=K) root rep G)
theorem jointDegree (v : Var (n:=n) (m:=m) (K:=K) root) : occurrences S₀ v≤3 :=
  CountSchedule.common_degree root rep n v
theorem jointWidth (c : Clause (Var (n:=n) (m:=m) (K:=K) root)) (hc:c∈S₀) : c.length≤3 :=
  CountSchedule.common_width root rep n c hc
attribute [local irreducible] commonFormula input
def combinedBank (B:Fin (2^n)) (G:Permissions m) : Bank S₀ A :=
  menu (X:=Var (n:=n) (m:=m) (K:=K) root) S₀ schedule.vars schedule.ports schedule.large
    (jointDegree (n:=n) (m:=m) (K:=K) root rep) (jointWidth (n:=n) (m:=m) (K:=K) root rep) A
    (input (n:=n) (m:=m) (K:=K) root rep B G)
#print axioms combinedBank
theorem combined_same (base:∀p,TruncatedProbeMenu.Base →+* A p) (B:Fin (2^n)) (G:Permissions m) :
    combinedBank (n:=n) (m:=m) (K:=K) A root rep schedule B G=fun _ _=>0 :=
  same (X:=Var (n:=n) (m:=m) (K:=K) root) S₀ schedule.vars schedule.ports schedule.large
    (jointDegree (n:=n) (m:=m) (K:=K) root rep) (jointWidth (n:=n) (m:=m) (K:=K) root rep)
    A (input (n:=n) (m:=m) (K:=K) root rep B G) base
attribute [local semireducible] commonFormula
def combinedValue (B:Fin (2^n)) (G:Permissions m) : ℤ := contraction (combinedHost (n:=n) (m:=m) (K:=K)
  (a:=CountSchedule.dim S₀) (r:=64) (h:=CountSchedule.batches S₀) root rep L C B G)
theorem combined_value (B:Fin (2^n)) : combinedValue (n:=n) (m:=m) (K:=K) root rep schedule B (successor m)=(B.val:ℤ) := by
  have loops (i : Fin (OrdinaryMenuPermission.N m)) : successor m i i=false := by
    unfold successor
    apply decide_eq_false
    intro eq_
    exact (show finRotate (m+2) i≠i by simp) eq_.symm
  unfold combinedValue
  rw [combined_count (n:=n) (m:=m) (K:=K) (h:=CountSchedule.batches S₀) root rep L C B _ loops,cycle_one,Nat.mul_one]
attribute [local irreducible] combinedBank combinedValue
theorem masked_lower {I : Type} (base : ∀p,TruncatedProbeMenu.Base →+* A p)
    (observe : Bank S₀ A→Binary I) (reply : Fin (2^n)→I→Bool)
    (correct : ∀B:Fin (2^n),((observe (combinedBank (n:=n) (m:=m) (K:=K) A root rep schedule B (successor m))).result (reply B):ℤ)=
      combinedValue (n:=n) (m:=m) (K:=K) root rep schedule B (successor m)) :
    n≤(observe (fun _ _=>0)).depth := by
  apply Binary.necessary (n:=n) _ reply
  intro B
  have view:=combined_same (n:=n) (m:=m) (K:=K) A root rep schedule base B (successor m)
  have actual:=correct B
  rw [view,combined_value] at actual
  rw [each]
  exact Int.ofNat_inj.mp actual

theorem at_one (pos : 0<n) (G : Permissions m) (loop : ∀i,G i i=false) :
    combinedValue (n:=n) (m:=m) (K:=K) root rep schedule ⟨1,one_lt_pow₀ (by decide : 1<2) pos.ne'⟩ G=
      (Nat.card (GlobalParityHamiltonianHard.Supported G):ℤ) := by
  let B : Fin (2^n) := ⟨1,one_lt_pow₀ (by decide : 1<2) pos.ne'⟩
  unfold combinedValue
  exact (combined_count (n:=n) (h:=CountSchedule.batches S₀) root rep L C B G loop).trans
    (congrArg (Nat.cast:ℕ→ℤ) (one_mul _))

end Paper7.OrdinaryMenuThreshold.Masked
#print axioms Paper7.OrdinaryMenuThreshold.Masked.same
#print axioms Paper7.OrdinaryMenuThreshold.Masked.threshold_lower
#print axioms Paper7.OrdinaryMenuThreshold.Masked.masked_lower
#print axioms Paper7.OrdinaryMenuThreshold.Masked.at_one
