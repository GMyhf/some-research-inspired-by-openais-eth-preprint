import Paper7.OrdinaryMenuOrderedD
import Paper7.OrdinaryMenuPaddedMainSchedule
import Paper7.OrdinaryMenuPaddedScopeDegree

set_option maxHeartbeats 1200000

/-! The actual chronological permission formula with fixed extra units
is fed to the direct scope optimizer. The output codes are its genuine
factor labels and the upper bound counts precisely the old positive units. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedMain
open DefinitionalCNF CNFCloning PhysicalCells OrdinaryPermissions OrdinaryMenuCore.Padded
open MainUniform MainLayout NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages SourceUnions HeavyWords
open OrdinaryMenuCore OrderedExtents Filter
open scoped Classical Topology BigOperators
attribute [local irreducible] OrderedExtents.Input.F

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k→Bool)
abbrev variableOrder := Order.fin p.n
def names (p : OrderedExtents.Input) (k : ℕ) := p.n+k

def request (sites : 0<(ids p.F fixed).n) (groups : 0<mainGroups (names p k)) :=
  scope (u:=mainCoordinates (names p k)-1) p.F fixed (variableOrder p) 3 3 sites groups (by decide)

def owner (sites : 0<(ids p.F fixed).n) (groups : 0<mainGroups (names p k)) :
    CopyCuts.Port p.N p.k→Word (mainCoordinates (names p k)-1) (Fin (mainGroups (names p k))) :=
  oldOwner p.F fixed (request p fixed sites groups).fgroup p.pins

theorem printed : ∃D : Decider,∃o : Fin D.k,∃A e n₀ : ℕ,∀p : OrderedExtents.Input,n₀≤p.N→∀(k : ℕ)(fixed : Fin k→Bool),
    let n:=names p k
    ∃(sites : 0<(ids p.F fixed).n)(groups : 0<mainGroups n),
    let q:=request p fixed sites groups
    q.Q=mainCoordinates n ∧ 5120≤q.r ∧
    (q.r^q.Q)^256≤2*n ∧
    ∃t≤A*(q.raw.length+1)^e,
      FileCall.Returns D o (Fields.word q.raw) (Fields.word q.directory) t (A*(q.raw.length+1)^e) ∧
      ∀z : Word (mainCoordinates n-1) (Fin q.r),
      q.r^q.Q*size (owner p fixed sites groups) z≤2*lengthSum (host p.F fixed) := by
  obtain ⟨D,o,A,e,run⟩:=MainUniform.Scope.Source.original
  obtain ⟨cutoff,parameters⟩:=eventually_atTop.mp eventual_scope_parameters
  refine ⟨D,o,A,e,max 2 cutoff,?_⟩
  intro p lower k fixed n
  have large : 2≤p.N:= (Nat.le_max_left ..).trans lower
  have min_ : cutoff≤p.N:= (Nat.le_max_right ..).trans lower
  have nlarge : p.N≤n := (p.large_names large).trans (Nat.le_add_right ..)
  have nI : n≤lengthSum (host p.F fixed) := by rw [literal_count];exact Nat.add_le_add_right p.used _
  obtain ⟨alphabet,coords,words_,bins,ports⟩:=parameters n (min_.trans nlarge) _ nI
  have sites : 0<(ids p.F fixed).n:=by rw [OrdinaryMenuCore.Padded.incidences];omega
  have groups : 0<mainGroups n:=by omega
  let q:=request p fixed sites groups
  have times : q.Q=mainCoordinates n := by change mainCoordinates n-1+1=mainCoordinates n;omega
  have depth_ : (q.r^q.Q)^256≤2*n := by
    rw [times]
    exact printed_words (mainGroups n) (mainCoordinates n) (mainLog n) n groups (by omega) words_ rfl
  have num : q.I=lengthSum (host p.F fixed):=OrdinaryMenuCore.Padded.incidences ..
  have dim : Fintype.card (Label (Fin q.Q) (Fin q.r))=(mainGroups n*mainGroups n)^mainCoordinates n:=by
    simp only [Label,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,times];rfl
  have bins' : 2*(q.b+q.w)*(Fintype.card (Label (Fin q.Q) (Fin q.r)))^2≤q.I:=by rw [dim,num];exact bins
  have ports' : 2*q.Q*q.r^2≤q.V:=by rw [times];exact ports
  have bv:=variable_degree (u:=mainCoordinates n-1) p.F fixed (variableOrder p) 3 3 sites groups (by decide)
    (degree p.F fixed (OrderedD.degrees p))
  have bf:=factor_degree (u:=mainCoordinates n-1) p.F fixed (variableOrder p) 3 3 sites groups (by decide)
    (width p.F fixed p.ready.2.1)
  obtain ⟨t,clock,returned,_,loads,_⟩:=run q bv bf bins' ports'
  refine ⟨sites,groups,times,alphabet,depth_,t,clock,returned,?_⟩
  let cl:=q.fgroup
  let var:=fun v=>q.vgroup ((vars (k:=k) (variableOrder p)).name.symm v)
  have cells (x y : Word (mainCoordinates n-1) (Fin q.r)) :
      (Fintype.card (Fin q.r)^(mainCoordinates n-1+1))^2*size (main p.F fixed cl var) (x,y)≤2*lengthSum (host p.F fixed) := by
    have h:=loads (packedLabel x y)
    have corr:=correspondence (u:=mainCoordinates n-1) p.F fixed (variableOrder p) 3 3 sites groups (by decide) x y
    change size (main p.F fixed cl var) (x,y)=
      MainLayout.multiplicity q.var q.fac q.vgroup q.fgroup (packedLabel x y) at corr
    rw [←corr] at h
    have d:Fintype.card (Label (Fin q.Q) (Fin q.r))=(q.r^q.Q)^2:=by simp [Label,mul_pow,pow_two]
    simpa only [d,num,Fintype.card_fin] using h
  intro z
  have work:=main_density p.F fixed cl var p.pins cells z
  rw [literal_count]
  simpa only [Fintype.card_fin] using work

end Paper7.OrdinaryMenuPublic.OrderedMain
#print axioms Paper7.OrdinaryMenuPublic.OrderedMain.printed
