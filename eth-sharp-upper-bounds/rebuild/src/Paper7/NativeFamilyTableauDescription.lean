import Paper7.NativeFamilyTableauOutput
import Paper7.NativeBooleanPackage
import Paper7.NativeBooleanValidity

/-! The generated query is a complete one-bit native arithmetic file,
including original input count, precision, every gate, and output copy. -/
namespace Paper7.WordSimulation.MultiTape.FamilyTableau
open CounterCode.Stmt.Emitter BooleanTree UniformTableau NativeBinary

def description (F : Family k) (params : Fin k→Term d) (n L T z : Term d) (v : Fin d→ℕ) : NativeBoolean.Description:=
  ⟨n.eval v,1,NativeBoolean.complete (gates F params n L T v) [(outputAddress F params n L T z).eval v]⟩

def writer (F : Family k) (params : Fin k→Term d) (n L T z : Term d):=
  NativeBoolean.packaged n (.constant 1)
    (NativeBoolean.fullPrinter n (memWidth F params n L T) (program F params n L T)
      (.constant 1) (outputAddress F params n L T z).up)

theorem written (F : Family k) (params : Fin k→Term d) (n L T z : Term d) (v : Fin d→ℕ) :
    (writer F params n L T z).text v=(description F params n L T z v).write := by
  apply NativeBoolean.package_printed
  have h:=NativeBoolean.full_printed n (memWidth F params n L T) (program F params n L T)
    (.constant 1) (outputAddress F params n L T z).up v
  simpa only [NativeBoolean.positions,Term.eval,List.range_one,List.map_cons,List.map_nil,Term.lifted] using h

theorem gates_room (F : Family k) (params : Fin k→Term d) (n L T : Term d) (v : Fin d→ℕ) :
    width F params n L T v≤(gates F params n L T v).length+n.eval v := by
  have h:=input_fits F params n L T v
  simp only [gates,RelativeSSA.rawGates,List.length_append,RelativeSSA.padding,List.length_replicate,RelativeSSA.size]
  omega

theorem description_valid (F : Family k) (params : Fin k→Term d) (n L T z : Term d) (v : Fin d→ℕ) :
    NativeBoolean.Valid (18*(n.eval v+1)) (description F params n L T z v).body := by
  apply NativeBoolean.complete_valid (n.eval v+1) (gates F params n L T v)
    (RelativeSSA.raw_valid (n.eval v) (width F params n L T v) ((program F params n L T).rows v))
  intro i hi
  obtain rfl:=List.mem_singleton.mp hi
  rw [output_address]
  have h:=gates_room F params n L T v
  omega

theorem description_value {R : Type} [Ring R] (F : Family k) (params : Fin k→Term d) (n L T z : Term d) (v : Fin d→ℕ)
    (bound : ∀j,(params j).eval v≤L.eval v) (fits : n.eval v≤L.eval v) (range : z.eval v≤L.eval v+T.eval v)
    (bits : Fin (n.eval v)→Bool) :
    NativeBoolean.run (description F params n L T z v).body
      (NativeBoolean.initial (R:=R) (NativeBoolean.inputPorts (n.eval v)) bits) 0=
      NativeBoolean.bit ((MultiTape.run F.machine
        (F.boot (fun j=>(params j).eval v) (memory (List.ofFn bits))) (T.eval v)).tape (dataTape F) (z.eval v) 0) := by
  change NativeBoolean.run (NativeBoolean.complete _ [_]) _ 0=_
  rw [NativeBoolean.complete,NativeBoolean.run_append,NativeBoolean.pack_value]
  simp only [List.foldl_cons,List.foldl_nil,zero_add]
  exact output_value F params n L T z v bound fits range bits

#print axioms description_valid
#print axioms description_value
end Paper7.WordSimulation.MultiTape.FamilyTableau
