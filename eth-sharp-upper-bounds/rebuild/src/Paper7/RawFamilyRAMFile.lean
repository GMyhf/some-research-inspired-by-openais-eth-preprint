import Paper7.RawFamilyBinaryOutput
import Paper7.RawFamilyNativeMemory
import Paper7.NativeBooleanBinaryCode
import Paper7.WordMultiTapeUnreached

/-! Every original row-memory address is recoverable from the complete
standard output file. Addresses beyond its true terminal window are
zero because the original work tape is blank and has not been visited. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Interpreter NativeBinary

theorem initial_memory (F : Family k) (hk : k≤252) (xs : List (Token k)) (z : ℤ):
    (boot F hk xs).tape (memory F) z 0=false:=by
  rw [raw_boot]
  have ne:memory F≠sourceTape F:=by
    intro eq
    have pos:=congrArg Fin.val eq
    change registerCount F+1+3=registerCount F at pos
    omega
  change (if memory F=sourceTape F then _ else false)=false
  exact if_neg ne

theorem high_memory (F : Family k) (hk : k≤252) (xs : List (Token k)) (t z : ℕ) (far:t<z):
    (run (machine F hk) (boot F hk xs) t).tape (memory F) z 0=false:=by
  have origin:(boot F hk xs).head (memory F)=0:=by rw [raw_boot];rfl
  rw [unreached (machine F hk) (boot F hk xs) t (memory F) z 0
    (by rw [origin];right;omega),initial_memory]

def ram (source output : Input) (z : ℕ):=
  NativeBinary.memory (Fields.bits output) (source.1+1+source.1+z:ℕ)

theorem pair_ram (x : Input) (T : ℕ) (m : ℤ→Bool) (high : ∀z : ℕ,T<z→m z=false) (z : ℕ):
    ram x (pair x (fun i : Fin (T+1)=>m i.val)) z=m z:=by
  by_cases inside:z<T+1
  · exact NativeBoolean.BinaryCode.pair_choice x (fun i : Fin (T+1)=>m i.val) ⟨z,inside⟩
  · rw [high z (by omega)]
    apply NativeBinary.memory_blank
    right
    simp only [Fields.bits,List.length_ofFn,pair]
    omega

theorem all_files (F : Family k) (hk : k≤252):
    ∃D : Decider,∃out : Fin D.k,∃f : Input→Input,∃A d : ℕ,
      Preparation.PrintsWithin D out f (fun n=>A*(n+1)^d) ∧
      ∀(v : Fin k→ℕ) (xs : List Bool) (z : ℕ),
        ram (binarySource hk v xs) (f (binarySource hk v xs)) z=
          rows 0 (NativeBinary.memory xs) (F.rows v) z:=by
  obtain ⟨C,e,clocked⟩:=binary_clock F hk
  let P:=binaryFamily F hk C e
  let s:=binarySelection F hk C e
  obtain ⟨A,d,printed⟩:=FamilyFile.files P s
  refine ⟨FamilyFile.transducer P s,FamilyFile.output P s,_,A,d,printed,?_⟩
  intro v xs z
  obtain ⟨t,ht,data,halt⟩:=clocked v xs
  have text_:=binary_output F hk C e v xs t ht halt data
  rw [native_memory] at text_ data
  change ram (binarySource hk v xs) (Fields.word (FamilyFile.original P s (binarySource hk v xs))) z=_
  rw [text_,Fields.word_bits]
  apply pair_ram
  intro j far
  rw [←data j]
  exact high_memory F hk (file v xs) t j (lt_of_le_of_lt ht far)

#print axioms initial_memory
#print axioms all_files
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
