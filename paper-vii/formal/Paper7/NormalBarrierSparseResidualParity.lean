import Paper7.NormalBarrierBallPointFile
import Paper7.NativeGraphScoreCounter

namespace Paper7.NormalBarrier.SparseResidual
open NativeBinary LowWeight.Physical WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def foldBits (f:ℕ→Bool) (seed:Bool):ℕ→Bool
  | 0=>seed
  | j+1=>(foldBits f seed j).xor (f j)
def combine (dst:Term k):Family (k+1):=
  gateTemplate dst.up ((dst.up.plus (.constant 1)).plus index) dst.up Bool.xor
def accumulate (n dst:Term k):Family k:=.each n (combine dst)

theorem accumulated (n dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→Bool)
    (data_:∀i<n.eval v,m (dst.eval v+1+i:ℕ)=f i):
    let out:=rows 0 m ((accumulate n dst).rows v)
    out (dst.eval v)=foldBits f (m (dst.eval v)) (n.eval v) ∧ ∀j:ℕ,j≠dst.eval v → out j=m j:=by
  let d:=dst.eval v
  let P:=fun j (s:ℤ→Bool)=>s d=foldBits f (m d) j ∧ ∀i:ℕ,i≠d → s i=m i
  have init:P 0 m:=⟨rfl,fun _ _=>rfl⟩
  apply (NativeGraphCounter.folded (combine dst) n v m P init)
  intro j hj s h
  let e:=extend v j
  let next:=rows 0 s ((combine dst).rows e)
  have a:dst.up.eval e=d:=Term.lifted ..
  have b:((dst.up.plus (.constant 1)).plus index).eval e=d+1+j:=by change dst.up.eval e+1+index.eval e=_;rw [a,index_value]
  have edit (i:ℕ):next i=if i=d then (s d).xor (s (d+1+j:ℕ)) else s i:=by
    have wr:=oneGate dst.up ((dst.up.plus (.constant 1)).plus index) dst.up Bool.xor e s i
    rwa [a,b] at wr
  refine ⟨?_,fun i hi=>(edit i).trans ((if_neg hi).trans (h.2 i hi))⟩
  have flag:s (d+1+j:ℕ)=f j:=(h.2 _ (by omega)).trans (data_ j hj)
  change next d=_
  rw [edit,if_pos rfl,h.1,flag];rfl

end Paper7.NormalBarrier.SparseResidual
#print axioms Paper7.NormalBarrier.SparseResidual.accumulated

