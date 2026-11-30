import Paper7.NativeMomentStep
import Paper7.NativeJetZero

/-! The full original moment sum visits each real column once.
Only its actual binary index and original witness bit are read. -/
namespace Paper7.NativeMoment
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial BigOperators

def loopRows (w ell e h a flag count table acc cap N:ℕ):List Row:=
  (List.range N).flatMap (fun j=>stage w ell e h (a+h*j) (flag+j) count table acc cap)
def summand (R:Type) [CommRing R] (m:ℤ→Bool) (h a flag count j:ℕ):R:=
  if m (flag+j:ℕ) then (NativeJetBinaryPower.number (fun i=>m (a+h*j+i:ℕ)) h:R)^count else 0

theorem loop_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m source:ℤ→Bool) (h a flag count table_ acc cap N:ℕ)
    (ha:a+h*N≤acc) (hf:flag+N≤acc) (ht:table_+w*((n+1)*(n+1)*(n+1))≤acc)
    (ac:acc+NativeJetStore.size w ell (n+1)≤cap+1)
    (original:∀j:ℕ,j<acc → m j=source j)
    (zero:rep f hm degree m acc (0:AlgebraWord f w ell))
    (tc:tableHolds m (n+1) table_ (table (n:=n) f w))
    (steps:ℕ) (within:steps≤N):
    let out:=rows 0 m (loopRows w ell (n+1) h a flag count table_ acc cap steps)
    (∀j:ℕ,j≤cap → (j<acc ∨ acc+NativeJetStore.size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out acc (∑j∈Finset.range steps,summand (AlgebraWord f w ell) source h a flag count j):=by
  induction steps with
  | zero=>
    simp only [loopRows,List.range_zero,List.flatMap_nil,rows,Finset.range_zero,Finset.sum_empty]
    exact ⟨fun _ _ _=>by trivial,zero⟩
  | succ i ih=>
    have first:=ih (by omega)
    let mid:=rows 0 m (loopRows w ell (n+1) h a flag count table_ acc cap i)
    have old (j:ℕ) (hj:j<acc):mid j=m j:=first.1 j (by omega) (Or.inl hj)
    have src (j:ℕ) (hj:j<acc):mid j=source j:=(old j hj).trans (original j hj)
    have rowend:a+h*i+h≤acc:=by
      have hh:=Nat.mul_le_mul_left h (show i+1≤N by omega)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    have number_:NativeJetBinaryPower.number (fun j=>mid (a+h*i+j:ℕ)) h=
        NativeJetBinaryPower.number (fun j=>source (a+h*i+j:ℕ)) h:=by
      apply NativeJetBinaryPower.number_congr
      intro j hj
      exact src _ (by omega)
    have flag_:mid (flag+i:ℕ)=source (flag+i:ℕ):=src _ (by omega)
    have tab:=table_keep _ m mid old ht tc
    have next_:=stage_value f hm degree mid h (a+h*i) (flag+i) count table_ acc cap
      (∑j∈Finset.range i,summand (AlgebraWord f w ell) source h a flag count j)
      (by omega) (by omega) (by omega) ac first.2 tab
    dsimp only at next_
    rw [number_,flag_] at next_
    dsimp only
    simp only [loopRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun j hj away=>(next_.1 j hj away).trans (first.1 j hj away),?_⟩
    simpa only [Finset.sum_range_succ,summand] using next_.2

def code (w ell e h a flag count table acc cap N:ℕ):List Row:=
  zeroRows (NativeJetStore.size w ell e) acc++loopRows w ell e h a flag count table acc cap N

theorem value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (h a flag count table_ acc cap N:ℕ)
    (ha:a+h*N≤acc) (hf:flag+N≤acc) (ht:table_+w*((n+1)*(n+1)*(n+1))≤acc)
    (ac:acc+NativeJetStore.size w ell (n+1)≤cap+1)
    (tc:tableHolds m (n+1) table_ (table (n:=n) f w)):
    let out:=rows 0 m (code w ell (n+1) h a flag count table_ acc cap N)
    (∀j:ℕ,j≤cap → (j<acc ∨ acc+NativeJetStore.size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out acc (∑j∈Finset.range N,summand (AlgebraWord f w ell) m h a flag count j):=by
  let mid:=rows 0 m (zeroRows (NativeJetStore.size w ell (n+1)) acc)
  have zero_:=NativeJetZero.initialized f hm degree w ell acc m
  have old (j:ℕ) (hj:j<acc):mid j=m j:=zero_.1 j (Or.inl hj)
  have tab:=table_keep _ m mid old ht tc
  have result_:=loop_value f hm degree mid m h a flag count table_ acc cap N ha hf ht ac old zero_.2 tab N le_rfl
  dsimp only;simp only [code,rows_append]
  exact ⟨fun j hj away=>(result_.1 j hj away).trans (zero_.1 j away),result_.2⟩

def codeT (w ell e h a flag count table acc cap N:Term k):Family k:=
  .seq (zeroTemplate (NativeJetStore.sizeT w ell e) acc)
    (.each N (stageT w.up ell.up e.up h.up
      (a.up.plus (h.up.times (.var (Fin.last k)))) (flag.up.plus (.var (Fin.last k)))
      count.up table.up acc.up cap.up))

theorem printed (w ell e h a flag count table acc cap N:Term k) (v:Fin k→ℕ):
    (codeT w ell e h a flag count table acc cap N).rows v=
      code (w.eval v) (ell.eval v) (e.eval v) (h.eval v) (a.eval v) (flag.eval v) (count.eval v)
        (table.eval v) (acc.eval v) (cap.eval v) (N.eval v):=by
  simp only [codeT,Family.rows,zero_template,stage_printed,NativeJetStore.sizeT,Term.times_value,
    Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,code,loopRows,NativeJetStore.size]

#print axioms value
#print axioms printed
end Paper7.NativeMoment
