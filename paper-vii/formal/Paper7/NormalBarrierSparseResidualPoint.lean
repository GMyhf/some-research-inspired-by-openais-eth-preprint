import Paper7.NormalBarrierSparseResidualPins
import Paper7.NormalBarrierSparseResidualParity

namespace Paper7.NormalBarrier.SparseResidual
open LowWeight LowWeight.Physical CircuitEncoding NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable

def assigned (z o d:Term k):Rel (k+1):=pin z.up o.up d.up index
def flags (a W z o d:Term k):Rel (k+1):=made a.up W.up z.up o.up d.up index
def resultAt (S W H:Term k):=Point.outAt S W H
def consult (S W R z o a d H:Term k):Family k:=
  let b:=resultAt S W H
  .seq (Point.evaluate S W H (assigned z o d)) (.seq (NativeGraphCounter.fill R (b.plus (.constant 1)) H (flags a W z o d))
    (accumulate R b))
def residual (C:Circuit (Fin w)) (As:ℕ→Finset (Fin w)) (j:ℕ) (X:Finset (Fin w)):Bool:=
  foldBits (fun i=>decide (As i⊆X)) (C.eval (indicator X)) j

theorem changed_prefix {m s:ℤ→Bool} {H a:ℕ} {bits:Fin w→Bool} (eq:agree H s m) (fit:a+w≤H)
    (given:WindowBits m a bits):WindowBits s a bits:=
  fun i=>(eq (a+i.val) (by have h:=i.isLt;omega)).trans (given i)

theorem evaluated (S W R z o a d H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:Circuit (Fin w)) (Z O:Finset (Fin w))
    (As:ℕ→Finset (Fin w)) (xs:List Bool) (source:S.eval v=(sourceFile C).length) (wid:W.eval v=w)
    (room:2+S.eval v≤H.eval v) (code:CodeReady C m)
    (bounds:z.eval v+w≤H.eval v ∧ o.eval v+w≤H.eval v ∧ d.eval v+w≤H.eval v)
    (zero:WindowBits m (z.eval v) (indicator Z)) (one:WindowBits m (o.eval v) (indicator O))
    (mask:WindowBits m (d.eval v) (fun i:Fin w=>bit xs i.val))
    (range_:∀i<R.eval v,a.eval v+w*i+w≤H.eval v)
    (records:∀i<R.eval v,WindowBits m (a.eval v+w*i) (indicator (As i))):
    let out:=rows 0 m ((consult S W R z o a d H).rows v)
    out ((resultAt S W H).eval v)=residual C As (R.eval v) (ones Z O xs) ∧ agree (H.eval v) out m:=by
  let X:=ones Z O xs;let b:=resultAt S W H;let p:=assigned z o d;let pred:=flags a W z o d
  let q:=Point.evaluate S W H p;let first_:=rows 0 m (q.rows v)
  let mid:=rows 0 first_ ((NativeGraphCounter.fill R (b.plus (.constant 1)) H pred).rows v)
  let f:=fun i=>decide (As i⊆X)
  have truth (i:ℕ) (hi:i<w):p.holds (extend v i) m (H.eval v) ↔ bit (asList X) i=true:=by
    let j:Fin w:=⟨i,hi⟩
    have h:=pinned_at z.up o.up d.up index (extend v i) m (H.eval v) Z O xs j (index_value ..)
      (by simpa only [Term.lifted] using bounds) (by simpa only [Term.lifted] using zero)
      (by simpa only [Term.lifted] using one) (by simpa only [Term.lifted] using mask)
    exact h.trans (by change (j∈X)↔bit (asList X) j.val=true;rw [indicator_at];simp [indicator])
  obtain ⟨point,keep⟩:=Point.observed S W H p v m C (asList X) source wid List.length_ofFn room code truth
  change first_ (b.eval v)=C.eval (inputs w (asList X)) at point;change agree (H.eval v) first_ m at keep
  have io:inputs w (asList X)=indicator X:=funext (indicator_at X)
  have high:H.eval v≤b.eval v:=by change H.eval v≤(H.eval v+2+S.eval v)+W.eval v;omega
  have flag_ (i:ℕ) (hi:i<R.eval v):pred.holds (extend v i) first_ (H.eval v)↔As i⊆X:=by
    let e:=extend v i
    have h:=made_at a.up W.up z.up o.up d.up index e first_ (H.eval v) (As i) Z O xs
      (by rw [Term.lifted,wid]) (by rw [Term.lifted,index_value];exact range_ i hi)
      (by simpa only [e,Term.lifted] using bounds)
      (by rw [Term.lifted];exact changed_prefix keep bounds.1 zero)
      (by rw [Term.lifted];exact changed_prefix keep bounds.2.1 one)
      (by rw [Term.lifted];exact changed_prefix keep bounds.2.2 mask)
      (by rw [Term.lifted,index_value];exact changed_prefix keep (range_ i hi) (records i hi))
    exact h
  obtain ⟨previous,data⟩:=NativeGraphCounter.filled R (b.plus (.constant 1)) H pred v first_ (by change H.eval v≤b.eval v+1;omega)
  change agree (b.eval v+1) mid first_ at previous
  have values (i:ℕ) (hi:i<R.eval v):mid (b.eval v+1+i:ℕ)=f i:=(data i hi).trans (Bool.decide_congr (flag_ i hi))
  obtain ⟨ans,holds⟩:=accumulated R b v mid f values
  simp only [consult,Family.rows,rows_append]
  refine ⟨ans.trans ?_,?_⟩
  · change foldBits f (mid (b.eval v)) (R.eval v)=foldBits f (C.eval (indicator X)) (R.eval v)
    rw [previous _ (Nat.lt_succ_self _),point,io]
  · intro j hj;exact (holds j (by omega)).trans ((previous j (by omega)).trans (keep j hj))

end Paper7.NormalBarrier.SparseResidual
#print axioms Paper7.NormalBarrier.SparseResidual.evaluated

