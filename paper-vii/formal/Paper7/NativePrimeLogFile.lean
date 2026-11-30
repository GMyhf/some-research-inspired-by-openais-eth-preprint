import Paper7.NativePrimeLogTable
import Paper7.AlgebraPermissionExposedSliceFile
import Paper7.NativeBinaryView

namespace Paper7.NativePrimePowerTable
open NativeBinary NativePrimeLogarithm WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def generatorFile (q:ℕ):List Bool:=List.ofFn (fun g:Fin q=>decide (g.val=generator q))
def logarithmFile (q:ℕ):List Bool:=List.ofFn (fun i:Fin (q*(q-1))=>
  decide (0 < i.val/(q-1) ∧ i.val%(q-1)=logarithm q (generator q) (i.val/(q-1))))
def file (q:ℕ):List Bool:=generatorFile q++logarithmFile q

theorem full_file (b q:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (prime:(q.eval v).Prime):
    view (rows 0 m ((program b q).rows v)) ((top b q).eval v)
      (q.eval v+q.eval v*(q.eval v-1))=file (q.eval v):=by
  let out:=rows 0 m ((program b q).rows v)
  obtain ⟨gf,lf,_⟩:=complete b q v m prime
  have q1:0<q.eval v-1:=by have:=prime.two_le;omega
  rw [view_append,file]
  congr 1
  · rw [view_ofFn,generatorFile]
    apply congrArg List.ofFn;funext i;exact gf i.val i.isLt
  · rw [view_ofFn,logarithmFile]
    apply congrArg List.ofFn;funext i
    have aq:i.val/(q.eval v-1)<q.eval v:=
      (Nat.div_lt_iff_lt_mul q1).mpr i.isLt
    have eq_:i.val%(q.eval v-1)<q.eval v-1:=Nat.mod_lt _ q1
    have hv:=lf _ aq _ eq_
    have split:i.val/(q.eval v-1)*(q.eval v-1)+i.val%(q.eval v-1)=i.val:=by simpa only [Nat.mul_comm] using Nat.div_add_mod i.val (q.eval v-1)
    change out ((top b q).eval v+q.eval v+i.val:ℕ)=_
    change out ((top b q).eval v+q.eval v+i.val/(q.eval v-1)*(q.eval v-1)+i.val%(q.eval v-1):ℕ)=_ at hv
    simpa only [Nat.add_assoc,split] using hv

def routine:Family 1:=program (.constant 0) (.var 0)
def source (q:ℕ):Input:=RawFamily.binarySource (by decide:1≤252) (fun _=>q) []

theorem source_length (q:ℕ):(source q).1=8*(q+1):=by
  change (RawFamily.file (fun _:Fin 1=>q) []).length*8=_
  simp only [RawFamily.file,RawFamily.header,List.map_nil,List.append_nil,List.length_append,
    List.length_nil,List.length_replicate,List.length_singleton,Nat.zero_add]
  ring

theorem file_length (q:ℕ) (pos:0<q):(file q).length=q*q:=by
  simp only [file,generatorFile,logarithmFile,List.length_append,List.length_ofFn]
  have h:1+(q-1)=q:=by omega
  calc
    q+q*(q-1)=q*(1+(q-1)):=by ring
    _=q*q:=by rw [h]

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
      ∀q:ℕ,q.Prime→Fields.bits (f (source q))=file q:=by
  let q:Term 1:=.var 0
  obtain ⟨D,o,f,A,e,run_,output⟩:=PermissionExposedSliceFile.ordinary routine (by decide)
    (top (.constant 0) q) (q.plus (q.times (q.minus (.constant 1))))
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro Q prime
  have h:=output (fun _=>Q) []
  have law:=full_file (.constant 0) q (fun _=>Q) (memory []) prime
  change Fields.bits (f (source Q))=_
  exact h.trans (by simpa only [Term.plus,Term.eval,Bin.eval,Term.times_value] using law)

theorem original_clock (A e q:ℕ):A*((source q).1+1)^e≤(A*9^e)*(q+1)^e:=by
  rw [source_length]
  have small:8*(q+1)+1≤9*(q+1):=by omega
  calc
    A*(8*(q+1)+1)^e≤A*(9*(q+1))^e:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left small e)
    _=(A*9^e)*(q+1)^e:=by rw [mul_pow];ring

end Paper7.NativePrimePowerTable
#print axioms Paper7.NativePrimePowerTable.ordinary
