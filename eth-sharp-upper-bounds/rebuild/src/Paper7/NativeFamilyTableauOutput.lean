import Paper7.NativeFamilyTableauProgram
import Paper7.NativeBooleanOriginalInputs

namespace Paper7.WordSimulation.MultiTape.FamilyTableau
open CounterCode.Stmt.Emitter BooleanTree UniformTableau NativeBinary

def dataTape (F : Family k):=(RecordSource.Physical.Producer.rear (k+F.recordPrinter.scratch)).slot 3

def machineAddress {q r B : ℕ} (_M : Machine q r B) (W n L T z : Term d) (tape : Fin r) (track : Fin B):=
  (W.minus (.constant 1)).minus
    (laneTerm q (baseTerm q r B n T (window L T)) (window L T) (.inr (tape,track)) (T.plus z))

def outputAddress (F : Family k) (params : Fin k→Term d) (n L T z : Term d):=
  machineAddress F.machine (memWidth F params n L T) n L T z (dataTape F) 0

theorem output_address (F : Family k) (params : Fin k→Term d) (n L T z : Term d) (v : Fin d→ℕ) :
    (outputAddress F params n L T z).eval v=width F params n L T v-1-
      laneLoc (controlSize F.machine)
        (rowBase (n.eval v) (T.eval v) (controlSize F.machine) (k+F.recordPrinter.scratch+5) 8 ((window L T).eval v))
        ((window L T).eval v) (.inr (dataTape F,(0:Fin 8))) (T.eval v+z.eval v) := by
  simp only [outputAddress,machineAddress,Term.minus,Term.plus,Term.eval,Bin.eval,UniformTableau.lane_value,base_value]
  rfl

theorem output_value {R : Type} [Ring R] (F : Family k) (params : Fin k→Term d) (n L T z : Term d) (v : Fin d→ℕ)
    (bound : ∀j,(params j).eval v≤L.eval v) (fits : n.eval v≤L.eval v) (range : z.eval v≤L.eval v+T.eval v)
    (bits : Fin (n.eval v)→Bool) :
    NativeBoolean.run (NativeBoolean.compile (gates F params n L T v))
      (NativeBoolean.initial (R:=R) (NativeBoolean.inputPorts (n.eval v)) bits)
      (18*(outputAddress F params n L T z).eval v)=
      NativeBoolean.bit ((MultiTape.run F.machine
        (F.boot (fun j=>(params j).eval v) (memory (List.ofFn bits))) (T.eval v)).tape (dataTape F) (z.eval v) 0) := by
  let ix : Fin ((window L T).eval v):=⟨T.eval v+z.eval v,by rw [window_value];dsimp [windowSize];omega⟩
  let c:Col (controlSize F.machine) (k+F.recordPrinter.scratch+5) 8 ((window L T).eval v):=.inr (.inr (dataTape F,(0:Fin 8)),ix)
  obtain ⟨i,position_,value⟩:=final_bits F params n L T v bound fits bits c
  have h:=NativeBoolean.raw_circuit_value (R:=R) (gates F params n L T v) (n.eval v) (width F params n L T v) bits i
  rw [value] at h
  rw [output_address]
  rw [position_] at h
  have pos : position (-(T.eval v:ℤ)) ix=(z.eval v:ℤ):=by
    simp only [position,ix,Nat.cast_add]
    omega
  simpa only [c,lane_loc,pin,pos,ix] using h

#print axioms output_value
end Paper7.WordSimulation.MultiTape.FamilyTableau
