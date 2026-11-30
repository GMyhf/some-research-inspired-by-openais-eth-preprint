import T2OuterDispatchIntegratedJoin
import T2OuterDispatchMeasured
import T2OuterDispatchDensity
import T2OuterDispatchPhysicalQueryEnvelope

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 MainSparse NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CanonicalStreamExact CanonicalSource
open SharpETH.GeneralSender.ClauseBank
open SharpETH.Compact.NativeIncidenceEnvelope (Query)

theorem terminal_bank_m {k : Nat} (x : Legal (k:=k))
    (pos : LeafBypass.Continue (normalized x.leafDecode)) :
    (actualTannerBank x pos).clauses.length = (actualTannerLeaf x pos).m := by
  have eq := congrArg List.length (actual_tanner_bank_rows x pos)
  simpa only [List.length_map] using eq

abbrev chargedLeafPlan {k : Nat} (x : Legal (k:=k))
    (pos : LeafBypass.Continue (normalized x.leafDecode)) : GreedyPlan k :=
  measuredPlan (actualTannerLeaf x pos) (actualTannerBank x pos) rfl (terminal_bank_m x pos) rfl

/-- Proof-only public scope of actual solver callbacks. No witness in this
predicate is made available on the input tape. -/
def InScope {k : Nat} (x : Legal (k:=k)) : Prop :=
  x.M=ETHSharpOuter.sourceParameter k x.vars ∧
    (∀ c H, ¬violation x.form x.M c H) ∧ clean x.form


def RealizedLeafRawQuery (k : Nat) (q : SharpETH.Compact.NativeIncidenceEnvelope.Query) : Prop :=
  ∃ (x : Legal (k:=k)), InScope x ∧
    ∃ p : LeafBypass.Continue (normalized x.leafDecode),
      let s := chargedLeafPlan x p
      (∃ j : Fin (3*s.table.n), ∃ i : Fin s.limit,
        let a := activeAt s j i
        q=withBasisScore a.request a.frames) ∨
      q=withBasisFinal s.final s.final.selectedRows


theorem realized_raw_positive {k : Nat} {q : SharpETH.Compact.NativeIncidenceEnvelope.Query} (h : RealizedLeafRawQuery k q) : 0<q.n := by
  obtain ⟨x,_,p,hq⟩ := h
  change (_ ∨ _) at hq
  have hp : 0<x.vars := (actualTannerLeaf x p).property.1
  rcases hq with ⟨j,i,e⟩|e
  · rw [e]
    exact hp
  · rw [e]
    exact hp

theorem actual_plan_measured_density (k : Nat) (hk : 0<k) (x : Legal (k:=k))
    (scope : InScope x) (p : LeafBypass.Continue (normalized x.leafDecode)) :
    let s := chargedLeafPlan x p
    s.table.clauses.length≤s.table.n*s.B := by
  have m2 : 2≤x.M := by
    rw [scope.1]
    exact (ETHSharpOuter.ThinSparse.parameter_test k
      (ETHSharpOuter.dyadicIndex (ETHSharpOuter.sourceScale x.vars))).1
  have step := actual_terminal_measured_density x p scope.1 m2 hk scope.2.1
  change (actualTannerBank x p).clauses.length≤x.vars*(actualTannerLeaf x p).B k
  rw [terminal_bank_m]
  exact step


#print axioms terminal_bank_m
#print axioms realized_raw_positive
#print axioms actual_plan_measured_density
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer