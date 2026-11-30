import Paper7.WordMultiTapeBinaryLoading
import Paper7.WordMultiTapePreset
import Mathlib.Data.Nat.Size

namespace Paper7.WordSimulation.MultiTape.BinaryLoader

theorem value_append (xs ys : List Bool) (n : ℕ) : value (xs++ys) n=value ys (value xs n) := by
  induction xs generalizing n with
  | nil=>rfl
  | cons b bs ih=>exact ih _

def binary (N : ℕ) : List Bool := N.bits.reverse

theorem binary_value (N : ℕ) : value (binary N) 0=N := by
  induction N using Nat.binaryRec' with
  | zero=>simp [binary,value]
  | bit b n legal ih=>
    rw [binary,Nat.bits_append_bit n b legal,List.reverse_cons,value_append]
    change value [b] (value (binary n) 0)=_
    rw [ih]
    cases b <;> simp [value,Nat.bit]

theorem binary_length (N : ℕ) : (binary N).length=N.size := by
  simp only [binary,List.length_reverse,Nat.size_eq_bits_len]

theorem binary_work (N : ℕ) : work (binary N) 0≤N.size*(4*N+3) := by
  simpa only [binary_length,binary_value] using work_bound (binary N) 0

def raw (xs : List Bool) : Config 1 4 2 :=
  ⟨fun _=>false,fun _=>0,fun i z h=>if i=0 then input xs z h else false⟩

def marks (i : Fin 4) : Option (Fin 2→Bool) :=
  if i=1 ∨ i=2 then some (fun _=>true) else none

def marked (xs : List Bool) := Preset.paint marks (raw xs)

theorem marking (xs : List Bool) :
    Sequential.transfer (control.put .read) (marked xs)=config xs ⟨.read,0,0,0⟩ := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i z h
    fin_cases i
    all_goals
      simp [marked,Preset.paint,raw,marks,driver,physical,tapes,letter,Streaming.sym]
      rfl

def loadedMachine : Machine (1+3+1) 4 2 :=
  Sequential.machine (Preset.machine marks) machine (control.put .read)

def ordinaryStart (xs : List Bool) : Config (1+3+1) 4 2 :=
  Sequential.leftState (control.put .read) (raw xs)

theorem ordinary_loaded (xs : List Bool) :
    ∃t,t≤work xs 0+2 ∧
      run loadedMachine (ordinaryStart xs) t=
        Sequential.rightState (fun _=>true) (config xs ⟨.read,xs.length,value xs 0,0⟩) ∧
      loadedMachine.table[code (read (run loadedMachine (ordinaryStart xs) t))]=none := by
  have first:run (Preset.machine marks) (raw xs) 1=marked xs:=Preset.one marks (raw xs) rfl
  have stop:(Preset.machine marks).table[code (read (run (Preset.machine marks) (raw xs) 1))]=none:=by
    rw [first]
    exact Preset.stopped marks (raw xs)
  obtain ⟨t,small,eq⟩:=Sequential.execute_by (Preset.machine marks) machine
    (control.put .read) (control.put .read) (raw xs) 1 (work xs 0) stop
  rw [first,marking,(loaded xs).1] at eq
  refine ⟨t,by omega,eq,?_⟩
  dsimp only [loadedMachine,ordinaryStart]
  simp only [eq,Sequential.right_stopped]
  exact (loaded xs).2.1

#print axioms binary_value
#print axioms ordinary_loaded
end Paper7.WordSimulation.MultiTape.BinaryLoader
