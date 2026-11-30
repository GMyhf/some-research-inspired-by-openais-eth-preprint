import Paper7.CircuitLanguageExactWidthEnumerateInputs
import Paper7.CircuitLanguageExactWidthEnumerateRun
import Paper7.CircuitLanguageSparseCalls

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open ReductionLanguages Relativized WordSimulation.MultiTape

def qbound (n : ℕ):=3*n+1
def bodyFee (K d n : ℕ):=7*(qbound n)+6*(K*(qbound n+1)^d+5+3)+2+14
def batchFee (K d n : ℕ):=n*bodyFee K d n+3*n+2+1+(3*n+6+1+1)+5

theorem body_poly (K d : ℕ):PolyBound (bodyFee K d):=by
  let I:=PolyBound.identity
  let one:=PolyBound.constant 1
  let q:=((PolyBound.constant 3).mul I).add one
  let r:=(PolyBound.constant K).mul ((q.add one).pow d)
  exact (((((PolyBound.constant 7).mul q).add ((PolyBound.constant 6).mul ((r.add (PolyBound.constant 5)).add (PolyBound.constant 3)))).add
    (PolyBound.constant 2)).add (PolyBound.constant 14))

theorem batch_poly (K d : ℕ):PolyBound (batchFee K d):=by
  let I:=PolyBound.identity
  let three:=(PolyBound.constant 3).mul I
  let one:=PolyBound.constant 1
  exact ((((((I.mul (body_poly K d)).add three).add (PolyBound.constant 2)).add one).add
     (((three.add (PolyBound.constant 6)).add one).add one)).add (PolyBound.constant 5))

theorem batch_paid (u : ℕ) (z : Word) (K d n : ℕ) (w:u≤n) (sz:z.length≤n) (amount:2^u≤n):
    anyFee (questions z u) (fun s=>K*(s+1)^d)≤batchFee K d n:=by
  let qs:=questions z u
  have count:qs.length=2^u:=by simp [qs,questions]
  have single (x : Word) (h:x∈qs):Scratch.Map.charge x.length (K*(x.length+1)^d+5+3) 1≤bodyFee K d n:=by
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
    have len:(query z u j).length=z.length+1+z.length+u:=by
      simp only [query,Counter.Tagged.pairWord,Fields.unary,List.length_append,List.length_replicate,List.length_singleton,CircuitEncoding.Code.field_length];omega
    have cap:(query z u j).length≤qbound n:=by rw [len];unfold qbound;omega
    have pow:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right cap 1) d)
    unfold Scratch.Map.charge bodyFee;omega
  have sum:=Batch.sum_le qs _ (bodyFee K d n) single
  have grow:=Nat.mul_le_mul_right (bodyFee K d n) (count.trans_le amount)
  change _≤n*bodyFee K d n+3*n+2+1+(3*n+6+1+1)+5
  unfold anyFee Batch.fee
  change (qs.map (fun x=>Scratch.Map.charge x.length (K*(x.length+1)^d+5+3) 1)).sum+3*qs.length+2+1+(3*qs.length+6+1+1)+5≤_
  omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.batch_paid

