import Paper7.NativeConvPairStore
import Paper7.NativeRationalFold

namespace Paper7.NativeConvPairLoop
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def body (w data a N d:Term h):Family (h+1):=
  NativeConvPairStep.store w.up
    (data.up.plus (w.up.times ((N.up.minus (.constant 1)).minus (.var (Fin.last h))))) a.up d.up
def loop (w data a N d:Term h):Family h:=.each N (body w data a N d)
def steps (w data a N d:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body w data a N d).rows (extend v i))

theorem computed (w data a N d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (q:ℕ→ℕ) (bound:ℕ)
    (qb:∀i<N.eval v,q i≤bound) (width:(bound+2)^N.eval v<2^w.eval v)
    (df:data.eval v+w.eval v*N.eval v≤a.eval v) (af:a.eval v+2*w.eval v≤d.eval v)
    (bits:∀i<N.eval v,view m (data.eval v+w.eval v*i) (w.eval v)=BitStream.low (w.eval v) (q i) [])
    (zero:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) 0 [])
    (one:view m (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) 1 [])
    (j:ℕ) (within:j≤N.eval v):
    let out:=rows 0 m (steps w data a N d v j)
    (∀i:ℕ,i<a.eval v → out i=m i) ∧
      view out (a.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.suffixPair q (N.eval v) j).1 [] ∧
      view out (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.suffixPair q (N.eval v) j).2 []:=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,zero,one⟩
  | succ j ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (steps w data a N d v j)
    have small:=NativeRational.suffix_bound q (N.eval v) j bound (by omega) qb
    have power:(bound+2)^j≤(bound+2)^N.eval v:=Nat.pow_le_pow_right (by omega) (by omega)
    have idx:N.eval v-1-j<N.eval v:=by omega
    have fit:data.eval v+w.eval v*(N.eval v-1-j)+w.eval v≤a.eval v:=by
      have h:=Nat.mul_le_mul_left (w.eval v) idx
      rw [Nat.mul_succ] at h
      omega
    have qnow:view now (data.eval v+w.eval v*(N.eval v-1-j)) (w.eval v)=
        BitStream.low (w.eval v) (q (N.eval v-1-j)) []:=
      (below_view m now (a.eval v) _ _ old.1 fit).trans (bits _ idx)
    have run_:=NativeConvPairStep.stored w.up
      (data.up.plus (w.up.times ((N.up.minus (.constant 1)).minus (.var (Fin.last h))))) a.up d.up
      (extend v j) now (q (N.eval v-1-j))
      (NativeRational.suffixPair q (N.eval v) j).1 (NativeRational.suffixPair q (N.eval v) j).2
    simp only [Term.lifted,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,extend,Fin.lastCases_last] at run_
    have hit:=run_ (lt_of_le_of_lt (small.1.trans power) width) fit af qnow old.2.1 old.2.2
    simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    rw [NativeRational.suffix_step q (N.eval v) j (by omega)]
    exact ⟨fun i hi=>(hit.1 i hi).trans (old.1 i hi),hit.2⟩

end Paper7.NativeConvPairLoop
#print axioms Paper7.NativeConvPairLoop.computed
