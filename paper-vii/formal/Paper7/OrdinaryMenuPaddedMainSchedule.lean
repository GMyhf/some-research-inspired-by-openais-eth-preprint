import Paper7.OrdinaryMenuPaddedScopeDegree
import Paper7.OrdinaryMenuSingleCuts

/-! The original MAIN schedule is feasible on the actual padded input.
Its variable count, rather than the unpadded permission count, fixes the
logarithm, alphabet and time nodes used by the scope printer. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open DefinitionalCNF CNFCloning OrdinaryPermissions PhysicalCells TwoPrinted
open OrdinaryMenuPublic
open MainUniform MainLayout NativeDfsControl NativeDfsControl.Files Filter
open scoped Classical Topology
attribute [local irreducible] HCPermissions.immutable

def mainLog (n:ℕ):=Nat.clog 2 n
def mainGroups (n:ℕ):=MainLayout.groups (mainLog n) (Nat.clog 2 (mainLog n))
def mainCoordinates (n:ℕ):=MainLayout.timeNodes (mainLog n) (Nat.clog 2 (mainLog n))

theorem eventual_scope_parameters:∀ᶠ n:ℕ in atTop,∀M:ℕ,n≤M→
    5120≤mainGroups n ∧ 0<mainCoordinates n ∧
    (mainGroups n*mainGroups n)^mainCoordinates n≤2^(mainLog n/128) ∧
    12*((mainGroups n*mainGroups n)^mainCoordinates n)^2≤M ∧
    2*mainCoordinates n*(mainGroups n)^2≤n:=by
  filter_upwards [MainLayout.eventual_layout_tests 1,
    MainSparse.clog_atTop.eventually (OrdinaryMenuCore.main_alphabet 5120),
    MainSparse.clog_atTop.eventually (eventually_ge_atTop 3)] with n tests alphabet large
  intro M enough
  have bounds:=tests M 3 3 enough (by simpa only [pow_one] using large)
    (by simpa only [pow_one] using large)
  obtain ⟨_,band_,time_,_,words_,cells_,names_,_⟩:=bounds
  refine ⟨alphabet,?_,words_,?_,names_⟩
  · change 0<MainLayout.timeNodes (Nat.clog 2 n) (Nat.clog 2 (Nat.clog 2 n))
    omega
  · simpa only [show 2*(3+3)=12 from rfl] using cells_

theorem actual_parameters:∀ᶠ N:ℕ in atTop,∀(root:Fin N)(seed:Pins N→Bool)
    (k:ℕ)(sign:Fin k→Bool)(w:Order (Variables root)),
    let n:=(vars (k:=k) w).n
    let M:=lengthSum (host (F root seed) sign)
    5120≤mainGroups n ∧ 0<mainCoordinates n ∧
    (mainGroups n*mainGroups n)^mainCoordinates n≤2^(mainLog n/128) ∧
    12*((mainGroups n*mainGroups n)^mainCoordinates n)^2≤M ∧
    2*mainCoordinates n*(mainGroups n)^2≤n:=by
  obtain ⟨n₀,large_⟩:=eventually_atTop.mp eventual_scope_parameters
  filter_upwards [eventually_ge_atTop (max 2 n₀)] with N large
  intro root seed k sign w
  have names:(vars (k:=k) w).n=Fintype.card (Variables root)+k:=by
    rw [(vars (k:=k) w).length_eq,Fintype.card_sum,Fintype.card_fin]
  have nb:N≤(vars (k:=k) w).n:=by
    rw [names]
    exact (core_names_large root (by omega) (PrintedWidths.positive_copies N)).trans (Nat.le_add_right ..)
  have enough:(vars (k:=k) w).n≤lengthSum (host (F root seed) sign):=by
    rw [names,literal_count]
    exact Nat.add_le_add_right (core_names_le root seed) _
  exact large_ _ (by omega) _ enough

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.eventual_scope_parameters
#print axioms Paper7.OrdinaryMenuCore.Padded.actual_parameters
