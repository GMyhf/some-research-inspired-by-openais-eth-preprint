import Paper7.CircuitLanguagePrimeGenerator
import Paper7.CircuitLanguageSparseEnvelope

/-! Bound the complete physical prime-record generator, including
the root search, exponential quota, actual trials, all input passes,
each record bit and the final output-head return. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeStream
open ReductionLanguages Relativized Counter SparseEnvelope
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem round_polynomial : PolyBound roundFee := by
  have N:=PolyBound.identity
  have c:=PolyBound.constant
  have W:=N.add (c 1)
  have digits:=ResidueDigits.polynomial
  have tw:=((c 2).mul N).add (c 1)
  have sv:=((c 7).mul N).add (c 2)
  have tr : PolyBound trialFee:=sv.add (((c 100).mul (W.pow 3)).add ((c 5).add tw))
  have scan : PolyBound (fun B=>scanFee B B):=(N.mul (((c 80).mul (W.pow 2)).add (c 5))).add ((c 40).mul ((N.add N).add (c 1)))
  have len : PolyBound lengthFee:=(c 2).mul (((c 10).mul N).add (c 3) |>.add (c 1))
  have num : PolyBound numberFee:=sv.add (digits.add tw)
  exact ((((tr.add scan).add len).add ((c 3).mul num)).add ((c 2).mul N)).add (c 20)

theorem original_price (k : ℕ) : Bound k (charged k) := by
  have N:=original k
  have D:=root k
  have P:=power k
  have smaller : Bound k (fun n=>2^(Fields.root k n)-1):=below P (fun _=>Nat.sub_le ..)
  have B : Bound k (fun n=>limit n (Fields.root k n)):=add (add (add N D) (candidates k)) (constant k 1)
  have r : Bound k (fun n=>rootFee n k):=poly (f:=id) (g:=fun n=>rootFee n k) N (root_price k)
  have f : Bound k (fun n=>roundFee (limit n (Fields.root k n))):=poly (f:=fun n=>limit n (Fields.root k n)) (g:=roundFee) B round_polynomial
  have quota_ : Bound k (fun n=>quotaFee n (Fields.root k n)) := by
    let c:=constant k
    have mulTime : Bound k (fun n=>WordSimulation.MultiTape.CounterCode.Stmt.productTime n (2^(Fields.root k n)-1)):=
      add (add (mul (c 7) N) (c 2)) (add (mul (add (mul (c 7) smaller) (c 5)) N) (c 1))
    have finish:=add (c 3) (add (add (mul (c 2) smaller) (c 1)) (add (add (mul (c 2) D) (c 1)) (c 1)))
    have powers:=add (add (mul (c 7) D) (c 3)) (add (mul (add (mul (c 10) P) (c 5)) D) (c 1))
    exact add (add (mul (c 7) D) (c 2)) (add powers (add (c 1) (add mulTime finish)))
  have sweep_ : Bound k (fun n=>sweepFee n (Fields.root k n)) := mul B (add f (constant k 2))
  have raw_ : Bound k (rawFee k):=add (add (add (add r (constant k 1)) quota_) (constant k 1)) sweep_
  exact add (add raw_ raw_) (constant k 4)

theorem provisioned (k : ℕ) (L : Language) (D : Decider) (T : ℕ→ℕ)
    (solves : ReductionLanguages.DecidesWithin D (Sparse.queryLanguage L (k+1)) T) (weak : ReductionCalls.Subexponential T) :
    ∃M : Decider,∃F : ℕ→ℕ,Bound k F ∧ ∀x,(Sparse.slice L x.1).card≤2^(Fields.root k x.1)→
      ∃t≤F x.1,let C:=WordSimulation.MultiTape.run M.machine (M.initial x) t
        M.stopped C ∧ (C.register M.accept=true↔L x) := by
  obtain ⟨a,b,le⟩:=Batch.sparse_price T weak k
  let remote:=fun n=>2^(a+b*(Fields.root k n+1))
  have cap : Bound k remote:=⟨a,b,fun _=>le_rfl⟩
  refine ⟨call (warm (machine k)) (port 18) (Batch.machine D),fun n=>charged k n+1+remote n,add (add (original_price k) (constant k 1)) cap,?_⟩
  intro x few
  obtain ⟨t,lt,ok,result⟩:=Batch.invoked (warm (machine k)) (port 18) k (charged k) (printed k) L D T solves x few
  exact ⟨t,lt.trans (Nat.add_le_add_left (le x.1 x.2) _),ok,result⟩
end Paper7.CircuitLanguages.Preparation.PrimeStream
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStream.original_price
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStream.provisioned
