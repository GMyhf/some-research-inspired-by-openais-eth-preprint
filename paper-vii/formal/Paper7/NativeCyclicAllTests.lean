import Paper7.NativeCyclicTestLoop
import Paper7.NativeAKSCyclicCorrectness

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem all_tested (w r modulus flag dst len:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) (rlarge:1<r.eval v) (nr:r.eval v<n) (positive:0<w.eval v)
    (rn:¬r.eval v∣n) (fitModulus:n<2^w.eval v)
    (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (fitExponent:n<2^len.eval v) (nf:modulus.eval v+w.eval v≤dst.eval v)
    (ff:flag.eval v+len.eval v≤dst.eval v)
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n [])
    (exponent:view m (flag.eval v) (len.eval v)=(BitStream.low (len.eval v) n []).reverse):
    let out:=rows 0 m ((allTests w r modulus flag dst len).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out (dst.eval v)=(by classical exact decide (CyclicTested n (r.eval v)):Bool):=by
  let start:=writeRow 0 m (gate 0 0 (dst.eval v) (fun _ _=>true))
  have old:∀i:ℕ,i<dst.eval v → start i=m i:=by
    intro i hi
    simp only [start,gate_value,if_neg (by omega:(i:ℤ)≠dst.eval v)]
  have initial:start (dst.eval v)=true:=by simp only [start,gate_value,if_true]
  have nnNow:view start (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
    (below_view m start (dst.eval v) _ _ old nf).trans nn
  have expNow:view start (flag.eval v) (len.eval v)=(BitStream.low (len.eval v) n []).reverse:=
    (below_view m start (dst.eval v) _ _ old ff).trans exponent
  have run_:=tests_iterated w r modulus flag dst len v start n rlarge nr positive rn
    fitModulus bounded fitExponent nf ff nnNow expNow initial (r.eval v) le_rfl
  simp only [allTests,Family.rows,gateTemplate,Term.eval,rows_append,rows]
  refine ⟨fun i hi=>(run_.1 i hi).trans (old i hi),?_⟩
  apply run_.2.trans
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,CyclicTested]

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.all_tested
