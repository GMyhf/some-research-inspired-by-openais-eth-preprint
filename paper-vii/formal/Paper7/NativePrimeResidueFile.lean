import Paper7.NativePrimeSignedResidue
import Paper7.NativePrimeLogarithm
import Paper7.AlgebraPermissionExposedSliceFile

namespace Paper7.NativePrimeBinaryResidue
open NativeBinary NativeJetBinaryPower NativeJetInteger WordSimulation.MultiTape
  CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem signed_value (q:ℕ) (pos:0<q) (negative:Bool) (bs:List Bool):
    signed q negative (exponent bs%q)=((integer negative bs:ℤ):ZMod q).val:=by
  letI:NeZero q:=⟨pos.ne'⟩
  cases negative
  · simp only [signed,Bool.false_eq_true,_root_.if_false,integer,Int.cast_natCast,ZMod.val_natCast]
  · simp only [signed,_root_.if_true,integer,Int.cast_neg,Int.cast_natCast,ZMod.neg_val',ZMod.val_natCast]

def baseT:Term 2:=(Term.var 1).plus (.constant 1)
def routine:Family 2:=program baseT (.var 0) (.constant 1) (.var 1) (.constant 0)
def resultT:Term 2:=top baseT (.var 0) (.var 1)
def params (q n:ℕ):Fin 2→ℕ:=![q,n]
def source (q:ℕ) (negative:Bool) (bs:List Bool):Input:=
  RawFamily.binarySource (by decide:2≤252) (params q bs.length) (negative::bs)
def residueFile (q:ℕ) (z:ℤ):List Bool:=List.ofFn (fun i:Fin q=>decide (i.val=(z:ZMod q).val))

theorem evaluated (q:ℕ) (pos:0<q) (negative:Bool) (bs:List Bool):
    view (rows 0 (memory (negative::bs)) (routine.rows (params q bs.length)))
      (resultT.eval (params q bs.length)) q=residueFile q (integer negative bs):=by
  let m:=memory (negative::bs);let v:=params q bs.length
  have gen:=signed_computed baseT (.var 0) (.constant 1) (.var 1) (.constant 0) v m pos
    (by change 1+bs.length≤bs.length+1;omega) (by change 0<bs.length+1;omega)
  have magnitude:value q (fun i=>m (1+i:ℕ)) bs.length=exponent bs%q:=by
    unfold value exponent
    apply congrArg (·%q)
    apply number_congr
    intro i _
    exact suffix_memory [negative] bs i
  have sg:m 0=negative:=by
    have h:=memory_at (negative::bs) ⟨0,by simp⟩
    exact h
  rw [view_ofFn,residueFile]
  apply congrArg List.ofFn;funext i
  have at_:=gen.1 i.val i.isLt
  change _=decide (i.val=signed q (m 0) (value q (fun j=>m (1+j:ℕ)) bs.length)) at at_
  rw [sg,magnitude,signed_value q pos negative bs] at at_
  exact at_

theorem source_length (q:ℕ) (negative:Bool) (bs:List Bool):
    (source q negative bs).1=8*(q+2*bs.length+2):=by
  change (RawFamily.file (params q bs.length) (negative::bs)).length*8=_
  simp only [RawFamily.file,RawFamily.header,List.length_append,List.length_replicate,
    List.length_map,List.length_cons,List.length_nil,Nat.zero_add]
  change (q+bs.length+(bs.length+1)+1)*8=8*(q+2*bs.length+2)
  ring

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
      ∀q:ℕ,0<q→∀negative:Bool,∀bs:List Bool,
        Fields.bits (f (source q negative bs))=residueFile q (integer negative bs):=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) resultT (.var 0)
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro q pos negative bs
  exact (out (params q bs.length) (negative::bs)).trans (evaluated q pos negative bs)

theorem original_clock (A e q:ℕ) (negative:Bool) (bs:List Bool):
    A*((source q negative bs).1+1)^e≤(A*17^e)*(q+bs.length+1)^e:=by
  rw [source_length]
  have small:8*(q+2*bs.length+2)+1≤17*(q+bs.length+1):=by omega
  calc
    A*(8*(q+2*bs.length+2)+1)^e≤A*(17*(q+bs.length+1))^e:=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left small e)
    _=(A*17^e)*(q+bs.length+1)^e:=by rw [mul_pow];ring

theorem canonical (q:ℕ) (pos:0<q) (z:ℤ):
    view (rows 0 (memory (sign z::binary z.natAbs)) (routine.rows (params q z.natAbs.size)))
      (resultT.eval (params q z.natAbs.size)) q=residueFile q z:=by
  have h:=evaluated q pos (sign z) (binary z.natAbs)
  rw [binary_length,NativeJetInteger.canonical] at h
  exact h

end Paper7.NativePrimeBinaryResidue
#print axioms Paper7.NativePrimeBinaryResidue.ordinary
#print axioms Paper7.NativePrimeBinaryResidue.canonical
