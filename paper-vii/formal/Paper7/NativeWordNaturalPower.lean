import Paper7.NativeWordProduct
import Paper7.NativeRadixEvaluate

namespace Paper7.NativeWordNaturalPower
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def body (w a c d:Term h):Family (h+1):=NativeWordProduct.update w.up a.up c.up d.up
def steps (w a c d:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body w a c d).rows (extend v i))
def program (w k a c d:Term h):Family h:=
  .seq (NativeRadixEvaluate.powerWord (.constant 0) w c) (.each k (body w a c d))

theorem iterated (w a c d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:Word (w.eval v))
    (af:a.eval v+w.eval v≤c.eval v) (cf:c.eval v+w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=encode (w.eval v) x)
    (one:view m (c.eval v) (w.eval v)=encode (w.eval v) (1:Word (w.eval v))) (j:ℕ):
    let out:=rows 0 m (steps w a c d v j)
    (∀i:ℕ,i<d.eval v → (i<c.eval v ∨ c.eval v+w.eval v≤ i) → out i=m i) ∧
      view out (c.eval v) (w.eval v)=encode (w.eval v) (x^j):=by
  induction j with
  | zero=>exact ⟨fun _ _ _=>rfl,by simpa only [pow_zero] using one⟩
  | succ j ih=>
    let now:=rows 0 m (steps w a c d v j)
    have old:∀i:ℕ,i<c.eval v → now i=m i:=fun i hi=>ih.1 i (by omega) (Or.inl hi)
    have xnow:view now (a.eval v) (w.eval v)=encode (w.eval v) x:=
      (below_view m now (c.eval v) _ _ old af).trans ax
    have run_:=NativeWordProduct.updated w.up a.up c.up d.up (extend v j) now
    repeat rw [Term.lifted] at run_
    have hit:=run_ x (x^j) (by omega) cf xnow ih.2
    have split:steps w a c d v (j+1)=steps w a c d v j++(body w a c d).rows (extend v j):=by
      simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split,rows_append,pow_succ']
    exact ⟨fun i hi away=>(hit.1 i hi away).trans (ih.1 i hi away),hit.2⟩

theorem powered (w k a c d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:ℕ)
    (af:a.eval v+w.eval v≤c.eval v) (cf:c.eval v+w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x []):
    let out:=rows 0 m ((program w k a c d).rows v)
    (∀i:ℕ,i<c.eval v → out i=m i) ∧
      view out (c.eval v) (w.eval v)=BitStream.low (w.eval v) (x^k.eval v) []:=by
  let start:=rows 0 m ((NativeRadixEvaluate.powerWord (.constant 0) w c).rows v)
  have seed:=NativeRadixEvaluate.power_written (Term.constant 0) w c v m
  simp only [Term.eval,pow_zero] at seed
  have one:view start (c.eval v) (w.eval v)=encode (w.eval v) (1:Word (w.eval v)):=
    seed.1.trans (by simpa only [Nat.cast_one] using (encode_cast (w.eval v) 1).symm)
  have xnow:view start (a.eval v) (w.eval v)=encode (w.eval v) (x:Word (w.eval v)):=
    ((below_view m start (c.eval v) _ _ seed.2 af).trans ax).trans (encode_cast _ _).symm
  have run_:=iterated w a c d v start (x:Word (w.eval v)) af cf xnow one (k.eval v)
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(run_.1 i (by omega) (Or.inl hi)).trans (seed.2 i hi),
    run_.2.trans (by rw [←Nat.cast_pow,encode_cast])⟩

end Paper7.NativeWordNaturalPower
#print axioms Paper7.NativeWordNaturalPower.powered
