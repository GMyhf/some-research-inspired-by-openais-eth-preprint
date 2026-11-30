import Paper7.NativeBooleanMachineWords
import Paper7.NativeBooleanPackage
import Paper7.NativeBooleanValidity

/-! The complete ordinary-machine-to-arithmetic compiler. Its one
output word includes all potentially written nonnegative cells of
the designated source tape and track, with the declared precision. -/

namespace Paper7.NativeBoolean.Tableau

open WordSimulation.MultiTape
open WordSimulation.MultiTape.UniformTableau
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def outputWidth (clock : Term 1) : Term 1:=clock.plus (Fixed.lengthTerm.plus (.constant 1))

theorem output_width (clock : Term 1) (n : ℕ) :
    (outputWidth clock).eval (Fixed.values n)=clock.eval (Fixed.values n)+n+1 := by
  simp only [outputWidth,Term.plus,Term.eval,Bin.eval,Fixed.lengthTerm,Fixed.values]
  omega

theorem output_fits (clock : Term 1) (n : ℕ) :
    clock.eval (Fixed.values n)+(outputWidth clock).eval (Fixed.values n)≤Fixed.windowWidth clock n := by
  rw [output_width]
  simp only [Fixed.windowWidth,window_value,windowSize,Fixed.lengthTerm,Term.eval,Fixed.values]
  omega

def description (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2) (n : ℕ) : Description:=
  ⟨n,(outputWidth clock).eval (Fixed.values n),code M ctrl clock (outputWidth clock) tape track n⟩

def packageWriter (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2) : Printer Symbol 1:=
  packaged Fixed.lengthTerm (outputWidth clock) (writer M ctrl clock (outputWidth clock) tape track)

theorem package_written (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2) (n : ℕ) :
    (packageWriter M ctrl clock tape track).text (Fixed.values n)=
      (description M ctrl clock tape track n).write :=
  package_printed _ _ _ _ _ (full_printed ..)

theorem description_valid (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1)
    (tape : Fin k) (track : Fin 2) (n : ℕ) :
    Valid (18*(n+1)) (description M ctrl clock tape track n).body := by
  apply complete_valid (n+1) (Fixed.gates M ctrl clock n)
    (RelativeSSA.raw_valid n (Fixed.space M ctrl clock n) (Fixed.rowsFor M ctrl clock n))
  intro i hi
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hi
  rw [source_address]
  have len : (Fixed.gates M ctrl clock n).length=
      (Fixed.space M ctrl clock n-n)+Fixed.space M ctrl clock n*(Fixed.rowsFor M ctrl clock n).length := by
    simp only [Fixed.gates,RelativeSSA.rawGates,List.length_append,RelativeSSA.padding,List.length_replicate,RelativeSSA.size]
  rw [len]
  omega

theorem description_value {R : Type} [CommRing R] (M : Machine q k 2) (ctrl : Fin q→Bool)
    (clock : Term 1) (tape : Fin k) (track : Fin 2) (n : ℕ) (x : Fin n→Bool) :
    NativeBoolean.run (description M ctrl clock tape track n).body
      (NativeBoolean.initial (R:=R) (inputPorts n) x) 0=
      (FiniteThreshold.number (outputBits M ctrl clock (outputWidth clock) tape track n x):R) :=
  word_value M ctrl clock (outputWidth clock) tape track n x (output_fits clock n)

theorem description_canonical (M : Machine q k 2) (ctrl : Fin q→Bool)
    (clock : Term 1) (tape : Fin k) (track : Fin 2) (n : ℕ) (x : Fin n→Bool) :
    let D:=description M ctrl clock tape track n
    (NativeBoolean.run D.body (NativeBoolean.initial (R:=FinitePrecision.Word D.precision) (inputPorts n) x) 0).val=
      FiniteThreshold.number (outputBits M ctrl clock (outputWidth clock) tape track n x) := by
  dsimp only
  rw [description_value,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (FiniteThreshold.number_lt _)

#print axioms description_valid
#print axioms description_canonical

end Paper7.NativeBoolean.Tableau
