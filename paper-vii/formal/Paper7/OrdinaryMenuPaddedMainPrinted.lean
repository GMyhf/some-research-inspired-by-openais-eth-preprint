import Paper7.OrdinaryMenuPaddedMainSchedule

/-! An actual ordinary machine prints the MAIN directory of the padded
Hamiltonian permission formula at the original schedule. Its degree and
capacity hypotheses are discharged from that same literal formula. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open DefinitionalCNF CNFCloning OrdinaryPermissions PhysicalCells TwoPrinted
open OrdinaryMenuPublic MainUniform MainLayout NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Filter
open SourceUnions HeavyWords
open scoped Classical Topology
attribute [local irreducible] HCPermissions.immutable HCPermissions.template
  HamiltonianPorts.formula host

/-- The full original output predicate, factored only to keep the large
physical input from unfolding while elaborating its dependent record type. -/
def PrintedAt {X : Type} (D : Decider) (o : Fin D.k) (A e : ℕ)
    (F : CNF X) {k : ℕ} (sign : Fin k→Bool) (w : Order X) : Prop :=
    let n:=(vars (k:=k) w).n
    ∃(sites:0<(ids (F) sign).n)(groups:0<mainGroups n),
    let q:=scope (u:=mainCoordinates n-1) (F) sign w 3 3 sites groups (by decide)
    q.Q=mainCoordinates n ∧ 5120≤q.r ∧
    ∃t≤A*(q.raw.length+1)^e,
      FileCall.Returns D o (Fields.word q.raw) (Fields.word q.directory) t (A*(q.raw.length+1)^e) ∧
      ∀x y:Word (mainCoordinates n-1) (Fin q.r),
        (q.r^q.Q)^2*size (main (F) sign q.fgroup
          (fun v=>q.vgroup ((vars (k:=k) w).name.symm v))) (x,y)
          ≤2*lengthSum (host (F) sign)

theorem universal_printed:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,
    ∀(X:Type)[DecidableEq X](F:CNF X)(k:ℕ)(sign:Fin k→Bool)(w:Order X),
    let n:=(vars (k:=k) w).n
    5120≤mainGroups n→0<mainCoordinates n→
    12*((mainGroups n*mainGroups n)^mainCoordinates n)^2≤lengthSum (host F sign)→
    2*mainCoordinates n*(mainGroups n)^2≤n→
    (∀c∈host F sign,c.length≤3)→(∀v,occurrences (host F sign) v≤3)→
    PrintedAt D o A e F sign w :=by
  obtain ⟨D,o,A,e,run⟩:=MainUniform.Scope.Source.original
  refine ⟨D,o,A,e,?_⟩
  intro X _ F k sign w n alphabet coordinates cells_ names_ widths degrees
  have groups:0<mainGroups n:=by omega
  have sites:0<(ids F sign).n:=by
    rw [incidences]
    have positive:0<12*((mainGroups n*mainGroups n)^mainCoordinates n)^2:=by positivity
    omega
  let q:=scope (u:=mainCoordinates n-1) F sign w 3 3 sites groups (by decide)
  have times:q.Q=mainCoordinates n:=by change mainCoordinates n-1+1=mainCoordinates n;omega
  have count:q.I=lengthSum (host F sign):=incidences _ _
  have dim:Fintype.card (Label (Fin q.Q) (Fin q.r))=(mainGroups n*mainGroups n)^mainCoordinates n:=by
    simp only [Label,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,times]
    rfl
  have binned:2*(q.b+q.w)*(Fintype.card (Label (Fin q.Q) (Fin q.r)))^2≤q.I:=by
    rw [dim,count]
    exact cells_
  have ported:2*q.Q*q.r^2≤q.V:=by rw [times];exact names_
  have bv:=variable_degree (u:=mainCoordinates n-1) F sign w 3 3 sites groups
    (by decide) degrees
  have bf:=factor_degree (u:=mainCoordinates n-1) F sign w 3 3 sites groups
    (by decide) widths
  obtain ⟨t,clock,returned,_,loads,_⟩:=run q bv bf binned ported
  refine ⟨sites,groups,times,alphabet,t,clock,returned,?_⟩
  intro x y
  have h:=loads (packedLabel x y)
  rw [←correspondence (u:=mainCoordinates n-1) F sign w 3 3 sites groups (by decide) x y] at h
  have d:Fintype.card (Label (Fin q.Q) (Fin q.r))=(q.r^q.Q)^2:=by
    simp [Label,mul_pow,pow_two]
  simpa only [d,count] using h

theorem original_printed:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,
    ∀ᶠ N:ℕ in atTop,∀(root:Fin N)(seed:Pins N→Bool)(k:ℕ)
      (sign:Fin k→Bool)(w:Order (Variables root)),
      PrintedAt D o A e (PhysicalCells.F (K:=printedK N) root seed) sign w :=by
  obtain ⟨D,o,A,e,run⟩:=universal_printed
  refine ⟨D,o,A,e,?_⟩
  filter_upwards [actual_parameters] with N parameters
  intro root seed k sign w
  obtain ⟨alphabet,coordinates,_,cells_,names_⟩:=parameters root seed k sign w
  have arity:=physical_arity root seed sign
  exact run (Variables root) (PhysicalCells.F (K:=printedK N) root seed) k sign w
    alphabet coordinates cells_ names_ arity.1 arity.2

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.universal_printed
#print axioms Paper7.OrdinaryMenuCore.Padded.original_printed
