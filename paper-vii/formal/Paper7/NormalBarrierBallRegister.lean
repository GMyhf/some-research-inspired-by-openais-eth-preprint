import Paper7.NormalBarrierLowWeightIteration

namespace Paper7.NormalBarrier.LowWeight.Scan
open Physical WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat NativeBinary

def Held (a:ℕ) (m init:ℤ→Bool):Prop:=∀i:ℕ, 2 ≤ i → i < a → m i=init i
def Mask (a w:ℕ) (m:ℤ→Bool) (xs:List Bool):Prop:=∀i<w,m (a+i:ℕ)=bit xs i
def add (ans:Term k):Family k:=gateTemplate (.constant 1) ans (.constant 1) (· || ·)
def code (q:Family k) (ans b W D:Term k):Family k:=.seq q (.seq (add ans) (.seq (advance b W D) (finishRound b W)))

structure Reader (q:Family k) (ans b W:Term k) (v:Fin k→ℕ) (init:ℤ→Bool) (f:List Bool→Bool):Prop where
  room:2≤b.eval v
  point:∀(m:ℤ→Bool) (xs:List Bool),xs.length=W.eval v→Held (b.eval v) m init→Mask (b.eval v) (W.eval v) m xs→
    let out:=rows 0 m (q.rows v)
    out (ans.eval v)=f xs ∧ agree (b.eval v+W.eval v) out m

theorem round_ (q:Family k) (ans b W D:Term k) (v:Fin k→ℕ) (init m:ℤ→Bool) (f:List Bool→Bool) (xs:List Bool)
    (rd:Reader q ans b W v init f) (len:xs.length=W.eval v) (held:Held (b.eval v) m init) (mask:Mask (b.eval v) (W.eval v) m xs):
    let out:=rows 0 m ((code q ans b W D).rows v)
    Held (b.eval v) out init ∧ Mask (b.eval v) (W.eval v) out (target (D.eval v) xs) ∧
      out 1=(m 1 || f xs) ∧ out 0=!(successor (D.eval v) xs).isSome:=by
  let a:=b.eval v;let w:=W.eval v;let d:=D.eval v
  let first_:=rows 0 m (q.rows v);let second:=rows 0 first_ ((add ans).rows v)
  let third:=rows 0 second ((advance b W D).rows v)
  have low:2≤a:=rd.room
  obtain ⟨value,pre⟩:=rd.point m xs len held mask
  change first_ (ans.eval v)=f xs at value;change agree (a+w) first_ m at pre
  have edit (j:ℕ):second j=if j=1 then first_ 1 || first_ (ans.eval v) else first_ j:=oneGate ..
  have sum:second 1=(m 1 || f xs):=by
    have p:first_ 1=m 1:=pre 1 (by omega)
    simpa only [Nat.cast_one,if_pos rfl,p,value] using edit 1
  have old (j:ℕ) (lo:2≤j) (hi:j<a+w):second j=m j:=(edit j).trans ((if_neg (by omega)).trans (pre j hi))
  have curr (i:ℕ) (hi:i<w):second (a+i:ℕ)=bit xs i:=(old _ (by omega) (by omega)).trans (mask i hi)
  obtain ⟨same,bs,stop⟩:=advanced b W D v second xs len.symm curr
  change agree a third second at same;change third ((flag b W).eval v)=_ at stop
  have end_ (j:ℕ):rows 0 third ((finishRound b W).rows v) j=
      if j=0 then third ((flag b W).eval v) else third j:=oneGate ..
  simp only [code,Family.rows,rows_append]
  refine ⟨fun i lo hi=>?_,fun i hi=>?_,?_,?_⟩
  · rw [end_,if_neg (by omega)]
    exact (same i hi).trans ((old i lo (by change i<a at hi;omega)).trans (held i lo hi))
  · rw [end_,if_neg (by change b.eval v+i≠0;omega)];exact bs i hi
  · have p:third 1=second 1:=same 1 (by omega)
    simpa only [Nat.cast_one,if_neg (by decide:1≠0),p,sum] using end_ 1
  · simpa only [Nat.cast_zero,if_pos rfl,stop] using end_ 0

end Paper7.NormalBarrier.LowWeight.Scan
#print axioms Paper7.NormalBarrier.LowWeight.Scan.round_

