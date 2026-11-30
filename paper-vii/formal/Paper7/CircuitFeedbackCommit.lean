import Paper7.CircuitFeedbackCopy

namespace Paper7.CircuitBlocks.Feedback.Search
open NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def commit (U F Y L T:Term k):Family k:=
  .seq (copy U T (plus1 F)) (.seq (gateTemplate Y Y F (fun x _=>x)) (gateTemplate Y L (.constant 0) (fun y l=>y || !l)))

theorem committed (U F Y L T:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (positive:0<F.eval v)
    (fy:F.eval v+1+U.eval v≤Y.eval v) (fl:F.eval v+1+U.eval v≤L.eval v) (ft:F.eval v+1+U.eval v≤T.eval v):
    let out:=rows 0 m ((commit U F Y L T).rows v)
    out 0=(m (Y.eval v) || !m (L.eval v)) ∧ out (F.eval v)=m (Y.eval v) ∧
    (∀i<U.eval v,out (F.eval v+1+i:ℕ)=m (T.eval v+i:ℕ)) ∧
    (∀i:ℕ,0 < i → i<F.eval v → out i=m i):=by
  let m1:=rows 0 m ((copy U T (plus1 F)).rows v)
  let m2:=rows 0 m1 ((gateTemplate Y Y F (fun x _=>x)).rows v)
  let m3:=rows 0 m2 ((gateTemplate Y L (.constant 0) (fun y l=>y || !l)).rows v)
  obtain ⟨field,past⟩:=copied U T (plus1 F) v m ft
  have y1:m1 (Y.eval v)=m (Y.eval v):=past _ (Or.inr fy)
  have l1:m1 (L.eval v)=m (L.eval v):=past _ (Or.inr fl)
  have mid (i:ℕ):m2 i=(if i=F.eval v then m1 (Y.eval v) else m1 i):=gateAt .. 
  have end_ (i:ℕ):m3 i=(if i=0 then (m2 (Y.eval v) || !m2 (L.eval v)) else m2 i):=gateAt ..
  simp only [commit,Family.rows,rows_append]
  change m3 0=(m (Y.eval v) || !m (L.eval v)) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · have stop_:m3 0=(m2 (Y.eval v) || !m2 (L.eval v)):=by simpa using end_ 0
    have y2:m2 (Y.eval v)=m (Y.eval v):=by rw [mid,if_neg (by omega),y1]
    have l2:m2 (L.eval v)=m (L.eval v):=by rw [mid,if_neg (by omega),l1]
    rw [stop_,y2,l2]
  · change m3 (F.eval v)=_;rw [end_,if_neg (by omega),mid,if_pos rfl,y1]
  · intro i hi;change m3 (F.eval v+1+i:ℕ)=_
    rw [end_,if_neg (by omega),mid,if_neg (by omega)];exact field i hi
  · intro i hi lt;change m3 i=_;rw [end_,if_neg (by omega),mid,if_neg (by omega)]
    exact past _ (Or.inl (by change i<F.eval v+1;omega))

end Paper7.CircuitBlocks.Feedback.Search
#print axioms Paper7.CircuitBlocks.Feedback.Search.committed

