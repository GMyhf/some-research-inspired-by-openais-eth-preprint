import Paper7.NativePrimeMonomialSource
import Paper7.NativeIntegerMonomial

namespace Paper7.NativePrimeMonomial
open NativeBinary NativeJetBinaryPower NativeJetInteger WordSimulation.MultiTape
  CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def routine:Family 2:=sourceProgram NativePrimeBinaryResidue.baseT (.var 0) (.constant 1) (.var 1) (.constant 0)
def resultT:Term 2:=outputAt NativePrimeBinaryResidue.baseT (.var 0) (.var 1)
def file (q:ℕ) (z:ℤ):List Bool:=List.ofFn (fun e:Fin (q-1)=>
  decide (0<NativeIntegerMonomial.residue q z ∧ e.val=NativeIntegerMonomial.exponent q z))

theorem evaluated (q:ℕ) (prime:q.Prime) (negative:Bool) (bs:List Bool):
    view (rows 0 (memory (negative::bs)) (routine.rows (NativePrimeBinaryResidue.params q bs.length)))
      (resultT.eval (NativePrimeBinaryResidue.params q bs.length)) (q-1)=file q (integer negative bs):=by
  let v:=NativePrimeBinaryResidue.params q bs.length
  let m:=memory (negative::bs)
  have gen:=original NativePrimeBinaryResidue.baseT (.var 0) (.constant 1) (.var 1) (.constant 0) v m prime
    (by change 1+bs.length≤bs.length+1;omega) (by change 0<bs.length+1;omega)
  have mag:NativePrimeBinaryResidue.value q (fun i=>m (1+i:ℕ)) bs.length=NativeJetBinaryPower.exponent bs%q:=by
    unfold NativePrimeBinaryResidue.value NativeJetBinaryPower.exponent
    apply congrArg (·%q);apply number_congr
    intro i _;exact suffix_memory [negative] bs i
  have sg:m 0=negative:=memory_at (negative::bs) ⟨0,by simp⟩
  rw [view_ofFn,file]
  apply congrArg List.ofFn;funext i
  have h:=gen i.val i.isLt
  change _=decide (0<NativePrimeBinaryResidue.signed q (m 0)
      (NativePrimeBinaryResidue.value q (fun j=>m (1+j:ℕ)) bs.length) ∧
    i.val=NativePrimeLogarithm.logarithm q (NativePrimeLogarithm.generator q)
      (NativePrimeBinaryResidue.signed q (m 0)
        (NativePrimeBinaryResidue.value q (fun j=>m (1+j:ℕ)) bs.length))) at h
  rw [sg,mag,NativePrimeBinaryResidue.signed_value q prime.pos negative bs] at h
  exact h

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
      ∀q:ℕ,q.Prime→∀negative:Bool,∀bs:List Bool,
        Fields.bits (f (NativePrimeBinaryResidue.source q negative bs))=file q (integer negative bs):=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) resultT ((Term.var 0).minus (.constant 1))
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro q prime negative bs
  exact (out (NativePrimeBinaryResidue.params q bs.length) (negative::bs)).trans (evaluated q prime negative bs)

theorem all_integers (q:ℕ) (prime:q.Prime) (z:ℤ):
    view (rows 0 (memory (sign z::binary z.natAbs)) (routine.rows (NativePrimeBinaryResidue.params q z.natAbs.size)))
      (resultT.eval (NativePrimeBinaryResidue.params q z.natAbs.size)) (q-1)=file q z:=by
  have h:=evaluated q prime (sign z) (binary z.natAbs)
  rw [binary_length,NativeJetInteger.canonical] at h
  exact h

end Paper7.NativePrimeMonomial
#print axioms Paper7.NativePrimeMonomial.ordinary
#print axioms Paper7.NativePrimeMonomial.all_integers
