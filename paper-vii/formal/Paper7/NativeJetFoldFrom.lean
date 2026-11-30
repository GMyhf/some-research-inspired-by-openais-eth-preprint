import Paper7.NativeJetFold

/-! A sequential product fold with a reusable workspace between the
retained source prefix and the live accumulator. -/
namespace Paper7.NativeJetFold
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial BigOperators

theorem multiplicative_from (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (source m:ℤ→Bool) (cutoff acc N:ℕ) (body:ℕ→List Row)
    (term:ℕ→AlgebraWord f w ell) (initial:AlgebraWord f w ell)
    (same:∀j:ℕ,j<cutoff → m j=source j) (unit:rep f hm degree m acc initial)
    (step:∀i,i<N → ∀(mem:ℤ→Bool) (y:AlgebraWord f w ell),
      (∀j:ℕ,j<cutoff → mem j=source j) → rep f hm degree mem acc y →
      (∀j:ℕ,j<cutoff → rows 0 mem (body i) j=mem j) ∧
        rep f hm degree (rows 0 mem (body i)) acc (y*term i)):
    (∀j:ℕ,j<cutoff → rows 0 m (runRows body N) j=m j) ∧
      rep f hm degree (rows 0 m (runRows body N)) acc (initial*∏i∈Finset.range N,term i):=by
  have initial_ (K:ℕ) (le_:K≤N):
      (∀j:ℕ,j<cutoff → rows 0 m (runRows body K) j=m j) ∧
        rep f hm degree (rows 0 m (runRows body K)) acc (initial*∏i∈Finset.range K,term i):=by
    induction K with
    | zero=>
      simp only [runRows,List.range_zero,List.flatMap_nil,rows,Finset.range_zero,Finset.prod_empty,mul_one]
      exact ⟨fun _ _=>by trivial,unit⟩
    | succ i ih=>
      have first:=ih (by omega)
      have next_:=step i (by omega) (rows 0 m (runRows body i))
        (initial*∏q∈Finset.range i,term q) (fun j hj=>(first.1 j hj).trans (same j hj)) first.2
      simp only [runRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append,Finset.prod_range_succ]
      exact ⟨fun j hj=>(next_.1 j hj).trans (first.1 j hj),by simpa only [mul_assoc] using next_.2⟩
  exact initial_ N le_rfl

#print axioms multiplicative_from
end Paper7.NativeJetFold
