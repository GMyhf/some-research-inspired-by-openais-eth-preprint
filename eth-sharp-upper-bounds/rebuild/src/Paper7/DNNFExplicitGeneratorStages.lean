import Paper7.DNNFExplicitCounterProgram
import Paper7.WordMultiTapeBinaryInput
import Paper7.WordMultiTapePlacedState

set_option exponentiation.threshold 1024

namespace Paper7.DNNF.Explicit.Generation
open WordSimulation.MultiTape

def loaderLayout : Placement.Layout 4 14 where
  slot:=![0,1,2,13]
  lookup j:=if j=0 then some 0 else if j=1 then some 1 else if j=2 then some 2
    else if j=13 then some 3 else none
  lookup_slot:=by intro i;fin_cases i <;> decide
  slot_lookup:=by intro j i h;fin_cases j <;> fin_cases i <;> simp_all

def counterLayout : Placement.Layout 13 14 where
  slot:=Fin.natAdd 1
  lookup j:=if h:0<j.val then some ⟨j.val-1,by omega⟩ else none
  lookup_slot:=by intro i;simp
  slot_lookup:=by
    intro j i h
    split at h
    · simp only [Option.some.injEq] at h
      apply Fin.ext
      have eq:=congrArg Fin.val h
      change 1 + i.val = j.val
      change j.val - 1 = i.val at eq
      omega
    · cases h

def blank (q : ℕ) : Config q 14 2 := ⟨fun _=>false,fun _=>0,fun _ _ _=>false⟩

def largeLoader : Machine 5 14 2 := Placement.machine loaderLayout (Placement.Layout.refl 2) BinaryLoader.loadedMachine

def largeStart (xs : List Bool) : Config 5 14 2 :=
  Placement.fill loaderLayout (Placement.Layout.refl 2) (blank 5) (BinaryLoader.ordinaryStart xs)

def largeLoaded (xs : List Bool) : Config 5 14 2 :=
  Placement.fill loaderLayout (Placement.Layout.refl 2) (blank 5)
    (Sequential.rightState (fun _=>true) (BinaryLoader.config xs ⟨.read,xs.length,BinaryLoader.value xs 0,0⟩))

theorem load_large (xs : List Bool) :
    ∃t,t≤BinaryLoader.work xs 0+2 ∧ run largeLoader (largeStart xs) t=largeLoaded xs ∧
      largeLoader.table[code (read (largeLoaded xs))]=none := by
  obtain ⟨t,bound,actual,stopped⟩:=BinaryLoader.ordinary_loaded xs
  have finished:run largeLoader (largeStart xs) t=largeLoaded xs:=by
    rw [largeLoader,largeStart,Placement.run_fill,actual]
    rfl
  refine ⟨t,bound,finished,?_⟩
  apply (Placement.stopped_exact loaderLayout (Placement.Layout.refl 2) BinaryLoader.loadedMachine _).mpr
  simp only [largeLoaded,Placement.restrict_fill]
  simpa only [actual] using stopped

def markRest (i : Fin 14) : Option (Fin 2→Bool) :=
  if (3 : ℕ) ≤ i.val ∧ i.val ≤ (12 : ℕ) then some (fun _=>true) else none

def prepared (xs : List Bool) : Config 1 14 2 :=
  Preset.paint markRest (Sequential.transfer (fun _=>false) (largeLoaded xs))

def counterControl := (CounterBank.initial 0).register

def sourceBackground (xs : List Bool) (q : ℕ) : Config q 14 2 :=
  ⟨fun _=>false,fun i=>if i=0 then xs.length else 0,
    fun i z h=>if i=0 then BinaryLoader.input xs z h else false⟩

def counterStart (xs : List Bool) :=
  Placement.fill counterLayout (Placement.Layout.refl 2) (sourceBackground xs _)
    (CounterBank.initial (BinaryLoader.value xs 0))

def counterMachine := Placement.machine counterLayout (Placement.Layout.refl 2) CounterBank.machine

theorem handoff (xs : List Bool) :
    Sequential.transfer counterControl (prepared xs)=counterStart xs := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i z h
    fin_cases i
    all_goals
      simp [Sequential.transfer,prepared,Preset.paint,markRest,largeLoaded,Placement.fill,loaderLayout,
        Placement.Layout.refl,blank,Sequential.rightState,BinaryLoader.config,Cursors.frame,
        BinaryLoader.driver,BinaryLoader.physical,BinaryLoader.tapes,BinaryLoader.letter,
        counterLayout,sourceBackground,CounterBank.initial,CounterCode.frame,
        CounterCode.driver,CounterCode.physical,CounterCode.Stmt.Store.atPC,CounterBank.startStore,
        CounterCode.marks,CounterCode.origin,Streaming.sym,CounterBank.controller,
        CounterCode.Stmt.target,CounterBank.digits]
      rfl

#print axioms load_large
#print axioms handoff
end Paper7.DNNF.Explicit.Generation
