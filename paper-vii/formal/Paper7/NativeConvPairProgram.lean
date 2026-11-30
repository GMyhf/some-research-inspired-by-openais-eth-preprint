import Paper7.NativeConvPairLoop

namespace Paper7.NativeConvPairLoop
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def initial (w a:Term h):Family h:=
  .seq (zeroTemplate w a) (NativeRadixEvaluate.powerWord (.constant 0) w (a.plus w))
def program (w data a N:Term h):Family h:=
  .seq (initial w a) (loop w data a N (a.plus ((.constant 2:Term h).times w)))

theorem initialized (w a:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((initial w a).rows v)
    (∀i:ℕ,i<a.eval v → out i=m i) ∧
      view out (a.eval v) (w.eval v)=BitStream.low (w.eval v) 0 [] ∧
      view out (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) 1 []:=by
  let mid:=rows 0 m (zeroRows (w.eval v) (a.eval v))
  have old:∀i:ℕ,i<a.eval v → mid i=m i:=fun i hi=>map_old _ _ _ _ _ _ i hi
  have one:=NativeRadixEvaluate.power_written (.constant 0:Term h) w (a.plus w) v mid
  simp only [Term.plus,Term.eval,Bin.eval,pow_zero] at one
  simp only [initial,Family.rows,rows_append,zero_template]
  exact ⟨fun i hi=>(one.2 i (by omega)).trans (old i hi),
    (below_view mid _ (a.eval v+w.eval v) _ _ one.2 le_rfl).trans (zero_value ..),one.1⟩

theorem executed (w data a N:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (q:ℕ→ℕ) (bound:ℕ)
    (qb:∀i<N.eval v,q i≤bound) (width:(bound+2)^N.eval v<2^w.eval v)
    (df:data.eval v+w.eval v*N.eval v≤a.eval v)
    (bits:∀i<N.eval v,view m (data.eval v+w.eval v*i) (w.eval v)=BitStream.low (w.eval v) (q i) []):
    let out:=rows 0 m ((program w data a N).rows v)
    (∀i:ℕ,i<a.eval v → out i=m i) ∧
      view out (a.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.pairFold ((List.range (N.eval v)).map q)).1 [] ∧
      view out (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.pairFold ((List.range (N.eval v)).map q)).2 []:=by
  let start:=rows 0 m ((initial w a).rows v)
  have seed:=initialized w a v m
  have fields:∀i<N.eval v,view start (data.eval v+w.eval v*i) (w.eval v)=BitStream.low (w.eval v) (q i) []:=by
    intro i hi
    have fit:data.eval v+w.eval v*i+w.eval v≤a.eval v:=by
      have h:=Nat.mul_le_mul_left (w.eval v) hi
      rw [Nat.mul_succ] at h
      omega
    exact (below_view m start (a.eval v) _ _ seed.1 fit).trans (bits i hi)
  have run_:=computed w data a N (a.plus ((.constant 2:Term h).times w)) v start q bound qb width df
    (by simp only [Term.plus,Term.eval,Bin.eval,Term.times_value];exact le_rfl)
    fields seed.2.1 seed.2.2 (N.eval v) le_rfl
  rw [NativeRational.suffix_all] at run_
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(run_.1 i hi).trans (seed.1 i hi),run_.2⟩

end Paper7.NativeConvPairLoop
#print axioms Paper7.NativeConvPairLoop.executed
