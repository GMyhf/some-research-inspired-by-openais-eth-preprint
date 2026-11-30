import Paper7.OrdinaryMenuOrderedMain
import Paper7.MainUniformScopePacking

/-! The true bounded MAIN scope on the chronological ordinary input.
The optimizer's required variable and clause degree inequalities are
proved from the original CNF, and its two capacity inequalities hold
eventually at the actual completed variable count. -/
set_option maxHeartbeats 1400000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedScope
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuCore.Padded
open MainUniform MainLayout OrderedExtents OrderedMain Filter
open scoped Classical Topology
attribute [local irreducible] OrderedExtents.Input.F

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k → Bool)
  (sites : 0<(ids p.F fixed).n) (groups : 0<mainGroups (names p k))
def BinCapacity : Prop :=
  2*((request p fixed sites groups).b+(request p fixed sites groups).w)*
    (Fintype.card (Label (Fin (request p fixed sites groups).Q)
      (Fin (request p fixed sites groups).r)))^2≤(request p fixed sites groups).I

def PortCapacity : Prop :=
  2*(request p fixed sites groups).Q*(request p fixed sites groups).r^2≤
    (request p fixed sites groups).V

def bounded
    (bins : BinCapacity p fixed sites groups)
    (ports : PortCapacity p fixed sites groups) : Scope.Bounded where
  toSource:=request p fixed sites groups
  vars_le:=variable_degree (u:=mainCoordinates (names p k)-1) p.F fixed (variableOrder p)
    3 3 sites groups (by decide) (degree p.F fixed (OrderedD.degrees p))
  facs_le:=factor_degree (u:=mainCoordinates (names p k)-1) p.F fixed (variableOrder p)
    3 3 sites groups (by decide) (width p.F fixed p.ready.2.1)
  bins:=bins
  groups_le:=ports

theorem original
    (bins : BinCapacity p fixed sites groups)
    (ports : PortCapacity p fixed sites groups) :
    (bounded p fixed sites groups bins ports).toSource=request p fixed sites groups := rfl

theorem eventually_ready : ∃n₀ : ℕ,∀p : OrderedExtents.Input,n₀≤p.N→
    ∀(k : ℕ)(fixed : Fin k → Bool),
    ∃(sites : 0<(ids p.F fixed).n)(groups : 0<mainGroups (names p k)),
      let q:=request p fixed sites groups
      2*(q.b+q.w)*(Fintype.card (Label (Fin q.Q) (Fin q.r)))^2≤q.I ∧
      2*q.Q*q.r^2≤q.V := by
  obtain ⟨n₀,parameters⟩ := eventually_atTop.mp eventual_scope_parameters
  refine ⟨max 2 n₀,?_⟩
  intro p large k fixed
  have two : 2≤p.N := by omega
  let n:=names p k
  have big : p.N≤n := (p.large_names two).trans (Nat.le_add_right ..)
  have used : n≤lengthSum (host p.F fixed) := by
    rw [literal_count]
    exact Nat.add_le_add_right p.used _
  obtain ⟨alphabet,coords,_,bins,ports⟩ := parameters n (by omega) _ used
  have sites : 0<(ids p.F fixed).n := by
    rw [OrdinaryMenuCore.Padded.incidences]
    omega
  have groups : 0<mainGroups n := by omega
  let q:=request p fixed sites groups
  have times : q.Q=mainCoordinates n := by
    change mainCoordinates n-1+1=mainCoordinates n
    omega
  have dim : Fintype.card (Label (Fin q.Q) (Fin q.r))=
      (mainGroups n*mainGroups n)^mainCoordinates n := by
    simp only [Label,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,times]
    rfl
  have num : q.I=lengthSum (host p.F fixed) := OrdinaryMenuCore.Padded.incidences ..
  refine ⟨sites,groups,?_,?_⟩
  · rw [dim,num]
    exact bins
  · rw [times]
    exact ports

end Paper7.OrdinaryMenuPublic.OrderedScope
#print axioms Paper7.OrdinaryMenuPublic.OrderedScope.bounded
#print axioms Paper7.OrdinaryMenuPublic.OrderedScope.original
#print axioms Paper7.OrdinaryMenuPublic.OrderedScope.eventually_ready
