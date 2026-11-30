import Paper7.NativeBooleanOriginalInputs
import Paper7.NativeBooleanOutputPrinter

/-! Complete actual output words of the original ordinary machine.
The requested tape cells become the printed Horner source references;
the resulting word is correct over the integers and at every sufficient
finite working width, with an empty private quotient-phase list. -/

namespace Paper7.NativeBoolean.Tableau

open WordSimulation.MultiTape
open WordSimulation.MultiTape.UniformTableau
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def sourceAddress (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2) : Term 2:=
  let W:=memWidth M ctrl Fixed.lengthTerm clock
  let window:=UniformTableau.window Fixed.lengthTerm clock
  let base:=baseTerm q k 2 Fixed.lengthTerm clock window
  (W.up.minus (.constant 1)).minus
    (laneTerm q base.up window.up (.inr (tape,track))
      (clock.up.plus (.var (Fin.last 1))))

theorem source_address (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2) (n j : ℕ) :
    (sourceAddress M ctrl clock tape track).eval (extend (Fixed.values n) j)=
      Fixed.space M ctrl clock n-1-
        laneLoc q (rowBase n (clock.eval (Fixed.values n)) q k 2 (Fixed.windowWidth clock n))
          (Fixed.windowWidth clock n) (.inr (tape,track)) (clock.eval (Fixed.values n)+j) := by
  simp only [sourceAddress,Term.minus,Term.eval,Bin.eval,Term.lifted,lane_value,
    Term.plus,extend,Fin.lastCases_last,base_value]
  rfl

def code (M : Machine q k 2) (ctrl : Fin q→Bool) (clock width : Term 1)
    (tape : Fin k) (track : Fin 2) (n : ℕ) : List Op:=
  complete (Fixed.gates M ctrl clock n)
    (positions width (sourceAddress M ctrl clock tape track) (Fixed.values n))

def writer (M : Machine q k 2) (ctrl : Fin q→Bool) (clock width : Term 1)
    (tape : Fin k) (track : Fin 2) : Printer Symbol 1:=
  fullPrinter Fixed.lengthTerm (memWidth M ctrl Fixed.lengthTerm clock)
    (program M ctrl Fixed.lengthTerm clock) width (sourceAddress M ctrl clock tape track)

def outputBits (M : Machine q k 2) (ctrl : Fin q→Bool) (clock width : Term 1)
    (tape : Fin k) (track : Fin 2) (n : ℕ) (x : Fin n→Bool) : Fin (width.eval (Fixed.values n))→Bool:=
  fun j=>(WordSimulation.MultiTape.run M (WordSimulation.MultiTape.initial (binaryStart ctrl k n) x)
    (clock.eval (Fixed.values n))).tape tape j.val track

theorem original_tape_bit {R : Type} [Ring R] (M : Machine q k 2) (ctrl : Fin q→Bool)
    (clock : Term 1) (tape : Fin k) (track : Fin 2) (n j : ℕ) (x : Fin n→Bool)
    (inside : clock.eval (Fixed.values n)+j<Fixed.windowWidth clock n) :
    NativeBoolean.run (compile (Fixed.gates M ctrl clock n))
      (NativeBoolean.initial (R:=R) (inputPorts n) x)
      (18*(sourceAddress M ctrl clock tape track).eval (extend (Fixed.values n) j))=
      bit ((WordSimulation.MultiTape.run M (WordSimulation.MultiTape.initial (binaryStart ctrl k n) x)
        (clock.eval (Fixed.values n))).tape tape (j:ℤ) track) := by
  let ix : Fin (Fixed.windowWidth clock n):=⟨clock.eval (Fixed.values n)+j,inside⟩
  let c : Col q k 2 (Fixed.windowWidth clock n):=.inr (.inr (tape,track),ix)
  have h:=original_final_bit (R:=R) M ctrl clock n x c
  rw [source_address]
  have addr : Fixed.addr clock n c=
      laneLoc q (rowBase n (clock.eval (Fixed.values n)) q k 2 (Fixed.windowWidth clock n))
        (Fixed.windowWidth clock n) (.inr (tape,track)) (clock.eval (Fixed.values n)+j) := rfl
  rw [addr] at h
  have pos : position (-(clock.eval (Fixed.values n):ℤ)) ix=(j:ℤ) := by
    simp only [position,ix,Nat.cast_add]
    ring
  simpa only [c,pin,pos] using h

theorem word_value {R : Type} [CommRing R] (M : Machine q k 2) (ctrl : Fin q→Bool)
    (clock width : Term 1) (tape : Fin k) (track : Fin 2) (n : ℕ) (x : Fin n→Bool)
    (inside : clock.eval (Fixed.values n)+width.eval (Fixed.values n)≤Fixed.windowWidth clock n) :
    NativeBoolean.run (code M ctrl clock width tape track n)
      (NativeBoolean.initial (R:=R) (inputPorts n) x) 0=
      (FiniteThreshold.number (outputBits M ctrl clock width tape track n x):R) := by
  rw [code,complete,run_append,pack_value]
  let O:=width.eval (Fixed.values n)
  let b:=outputBits M ctrl clock width tape track n x
  have bits : (positions width (sourceAddress M ctrl clock tape track) (Fixed.values n)).map
      (fun i=>NativeBoolean.run (compile (Fixed.gates M ctrl clock n))
        (NativeBoolean.initial (R:=R) (inputPorts n) x) (18*i))=
      (List.ofFn b).map (fun u=>bit (R:=R) u) := by
    apply List.ext_getElem
    · simp only [List.length_map,positions,List.length_map,List.length_range,List.length_ofFn]
    · intro i hi hj
      have lim : i<O := by simpa only [List.length_map,positions,List.length_map,List.length_range] using hi
      simp only [positions,List.getElem_map,List.getElem_range,List.getElem_ofFn]
      exact original_tape_bit M ctrl clock tape track n i x (by dsimp [O] at lim;omega)
  have h:=congrArg (fun xs : List R=>xs.foldl (fun z b=>z+z+b) 0) bits
  simp only [List.foldl_map] at h
  rw [h]
  rw [fold_number,number_ofFn,mul_zero,zero_add]

theorem word_private (M : Machine q k 2) (ctrl : Fin q→Bool) (clock width : Term 1)
    (tape : Fin k) (track : Fin 2) (n p : ℕ) :
    NativePrograms.PrivateProgram (raw (I:=Fin n)) [] p
      (fun x=>NativeBoolean.run (code M ctrl clock width tape track n) (NativeBoolean.initial (inputPorts n) x) 0) :=
  complete_private (inputPorts n) _ _ p

#print axioms original_tape_bit
#print axioms word_value
#print axioms word_private

end Paper7.NativeBoolean.Tableau
