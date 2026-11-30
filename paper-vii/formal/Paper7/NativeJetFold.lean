import Paper7.NativeJetStoreFrame

/-! Sequential physical register folds retain their entire source
prefix. The induction quantifies over the actual intermediate memory,
so a later call cannot assume discarded work registers are blank. -/
namespace Paper7.NativeJetFold
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial BigOperators

def runRows (body:ℕ→List Row) (N:ℕ):List Row:=(List.range N).flatMap body

theorem additive (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (source m:ℤ→Bool) (acc N:ℕ) (body:ℕ→List Row) (term:ℕ→AlgebraWord f w ell)
    (same:∀j:ℕ,j<acc → m j=source j) (zero:rep f hm degree m acc (0:AlgebraWord f w ell))
    (step:∀i,i<N → ∀(mem:ℤ→Bool) (y:AlgebraWord f w ell),
      (∀j:ℕ,j<acc → mem j=source j) → rep f hm degree mem acc y →
      (∀j:ℕ,j<acc → rows 0 mem (body i) j=mem j) ∧
        rep f hm degree (rows 0 mem (body i)) acc (y+term i)):
    (∀j:ℕ,j<acc → rows 0 m (runRows body N) j=m j) ∧
      rep f hm degree (rows 0 m (runRows body N)) acc (∑i∈Finset.range N,term i):=by
  have initial (K:ℕ) (le_:K≤N):
      (∀j:ℕ,j<acc → rows 0 m (runRows body K) j=m j) ∧
        rep f hm degree (rows 0 m (runRows body K)) acc (∑i∈Finset.range K,term i):=by
    induction K with
    | zero=>
      simp only [runRows,List.range_zero,List.flatMap_nil,rows,Finset.range_zero,Finset.sum_empty]
      exact ⟨fun _ _=>by trivial,zero⟩
    | succ i ih=>
      have first:=ih (by omega)
      have next_:=step i (by omega) (rows 0 m (runRows body i))
        (∑q∈Finset.range i,term q) (fun j hj=>(first.1 j hj).trans (same j hj)) first.2
      simp only [runRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append,Finset.sum_range_succ]
      exact ⟨fun j hj=>(next_.1 j hj).trans (first.1 j hj),next_.2⟩
  exact initial N le_rfl

theorem multiplicative (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (source m:ℤ→Bool) (acc N:ℕ) (body:ℕ→List Row) (term:ℕ→AlgebraWord f w ell)
    (same:∀j:ℕ,j<acc → m j=source j) (unit:rep f hm degree m acc (1:AlgebraWord f w ell))
    (step:∀i,i<N → ∀(mem:ℤ→Bool) (y:AlgebraWord f w ell),
      (∀j:ℕ,j<acc → mem j=source j) → rep f hm degree mem acc y →
      (∀j:ℕ,j<acc → rows 0 mem (body i) j=mem j) ∧
        rep f hm degree (rows 0 mem (body i)) acc (y*term i)):
    (∀j:ℕ,j<acc → rows 0 m (runRows body N) j=m j) ∧
      rep f hm degree (rows 0 m (runRows body N)) acc (∏i∈Finset.range N,term i):=by
  have initial (K:ℕ) (le_:K≤N):
      (∀j:ℕ,j<acc → rows 0 m (runRows body K) j=m j) ∧
        rep f hm degree (rows 0 m (runRows body K)) acc (∏i∈Finset.range K,term i):=by
    induction K with
    | zero=>
      simp only [runRows,List.range_zero,List.flatMap_nil,rows,Finset.range_zero,Finset.prod_empty]
      exact ⟨fun _ _=>by trivial,unit⟩
    | succ i ih=>
      have first:=ih (by omega)
      have next_:=step i (by omega) (rows 0 m (runRows body i))
        (∏q∈Finset.range i,term q) (fun j hj=>(first.1 j hj).trans (same j hj)) first.2
      simp only [runRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append,Finset.prod_range_succ]
      exact ⟨fun j hj=>(next_.1 j hj).trans (first.1 j hj),next_.2⟩
  exact initial N le_rfl

#print axioms additive
#print axioms multiplicative
end Paper7.NativeJetFold
