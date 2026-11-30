import Paper7.NativePrimeHornerBytes
import Paper7.NativeMomentSource
import Paper7.AlgebraPermissionExposedSliceFile

namespace Paper7.NativePrimeHorner
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  NativePrimeLogarithm CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def parameters (q n len w:ℕ):Fin 4→ℕ:=![q,n,len,w]
def coeffBase:Term 4:=.constant 0
def dataTop:Term 4:=(Term.var 1).times (.var 2)
@[irreducible] def routine:Family 4:=bytes dataTop (.var 0) coeffBase (.var 1) (.var 2) (.var 3)
def source (q n len w:ℕ) (c:ℕ→ℕ):Input:=
  RawFamily.binarySource (by decide:4≤252) (parameters q n len w) (NativeMoment.indexFile n len c)
def file (q len w:ℕ) (c:ℕ→ℕ):List Bool:=
  (BitStream.low w (polynomial (generator q) c len%q) []).reverse

theorem payload_word (n len:ℕ) (c:ℕ→ℕ) (j:ℕ) (hj:j<len):
    view (memory (NativeMoment.indexFile n len c)) (j*n) n=(BitStream.low n (c j) []).reverse:=by
  have h:=NativeMoment.blocks_field n len 0 j (fun i=>(BitStream.low n (c i) []).reverse)
    (fun _=>by simp only [List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero])
    (memory (NativeMoment.indexFile n len c)) hj (memory_view (NativeMoment.indexFile n len c))
  simpa only [Nat.zero_add,Nat.mul_comm] using h

theorem routine_value (q n len w:ℕ) (c:ℕ→ℕ) (prime:q.Prime) (positive:0<w)
    (small:∀j<len,c j<2^n):
    view (rows 0 (memory (NativeMoment.indexFile n len c)) (routine.rows (parameters q n len w)))
      ((fileAt dataTop (.var 0) (.var 3)).eval (parameters q n len w)) w=file q len w c:=by
  have h:=bytes_computed dataTop (.var 0) coeffBase (.var 1) (.var 2) (.var 3)
    (parameters q n len w) (memory (NativeMoment.indexFile n len c)) c
  simp only [parameters,coeffBase,Term.eval,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val] at h
  have fit:0+len*n≤dataTop.eval (parameters q n len w):=by
    rw [dataTop,Term.times_value]
    change 0+len*n≤n*len
    rw [Nat.zero_add,Nat.mul_comm]
  have hit:=h prime positive fit small (fun j hj=>by simpa only [Nat.zero_add] using payload_word n len c j hj)
  rw [routine]
  exact hit.1

theorem source_length (q n len w:ℕ) (c:ℕ→ℕ):
    (source q n len w c).1=8*(q+n+len+w+len*n+1):=by
  change (RawFamily.file (parameters q n len w) (NativeMoment.indexFile n len c)).length*8=_
  simp only [RawFamily.file,RawFamily.header,parameters,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add,NativeMoment.index_length]
  change (q+n+len+w+len*n+1)*8=_
  ring

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀q n len w:ℕ,∀c:ℕ→ℕ,q.Prime→0<w→(∀j<len,c j<2^n)→
        Fields.bits (f (source q n len w c))=file q len w c:=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide)
    (fileAt dataTop (.var 0) (.var 3)) (.var 3)
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro q n len w c prime positive small
  exact (out (parameters q n len w) (NativeMoment.indexFile n len c)).trans
    (routine_value q n len w c prime positive small)

theorem original_clock (A e q n len w:ℕ) (c:ℕ→ℕ):
    A*((source q n len w c).1+1)^e≤(A*17^e)*(q+n+len+w+1)^(2*e):=by
  rw [source_length]
  have prod:len*n≤(q+n+len+w+1)^2:=by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have sum:q+n+len+w+1≤(q+n+len+w+1)^2:=by nlinarith
  have small:8*(q+n+len+w+len*n+1)+1≤17*(q+n+len+w+1)^2:=by omega
  calc
    A*(8*(q+n+len+w+len*n+1)+1)^e≤A*(17*(q+n+len+w+1)^2)^e:=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left small e)
    _=(A*17^e)*(q+n+len+w+1)^(2*e):=by rw [mul_pow,←pow_mul];ring

end Paper7.NativePrimeHorner
#print axioms Paper7.NativePrimeHorner.ordinary
#print axioms Paper7.NativePrimeHorner.original_clock
