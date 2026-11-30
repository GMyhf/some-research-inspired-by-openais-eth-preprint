import Paper7.DNNFExplicitGeneratorStages

set_option exponentiation.threshold 1024

namespace Paper7.DNNF.Explicit.Generation
open WordSimulation.MultiTape

def setupMachine := Sequential.machine largeLoader (Preset.machine markRest) (fun _=>false)
def setupStart (xs : List Bool) := Sequential.leftState (fun _ : Fin 1=>false) (largeStart xs)
def setupFinal (xs : List Bool) := Sequential.rightState (largeLoaded xs).register (prepared xs)

theorem setup_run (xs : List Bool) :
    ∃t,t≤BinaryLoader.work xs 0+4 ∧ run setupMachine (setupStart xs) t=setupFinal xs ∧
      setupMachine.table[code (read (setupFinal xs))]=none := by
  obtain ⟨t,bound,actual,stopped⟩:=load_large xs
  have stop:largeLoader.table[code (read (run largeLoader (largeStart xs) t))]=none:=by
    simpa only [actual] using stopped
  have prep:run (Preset.machine markRest) (Sequential.transfer (fun _=>false) (largeLoaded xs)) 1=prepared xs:=
    Preset.one markRest _ rfl
  obtain ⟨s,small,eq⟩:=Sequential.execute_by largeLoader (Preset.machine markRest)
    (fun _=>false) (fun _=>false) (largeStart xs) t 1 stop
  simp only [actual,prep] at eq
  refine ⟨s,by omega,eq,?_⟩
  rw [setupMachine,setupFinal,Sequential.right_stopped]
  exact Preset.stopped markRest _

def counterFinal (xs : List Bool) :=
  Placement.fill counterLayout (Placement.Layout.refl 2) (sourceBackground xs _)
    (CounterBank.final (BinaryLoader.value xs 0))

theorem counter_run (xs : List Bool) :
    ∃t,t≤1024*(BinaryLoader.value xs 0+1)^4 ∧
      run counterMachine (counterStart xs) t=counterFinal xs ∧
      counterMachine.table[code (read (counterFinal xs))]=none := by
  obtain ⟨t,bound,actual,stopped⟩:=CounterBank.ordinary_graph (BinaryLoader.value xs 0)
  refine ⟨t,bound,?_,?_⟩
  · rw [counterMachine,counterStart,Placement.run_fill,actual]
    rfl
  · apply (Placement.stopped_exact counterLayout (Placement.Layout.refl 2) CounterBank.machine _).mpr
    simpa only [counterFinal,Placement.restrict_fill] using stopped

def machine := Sequential.machine setupMachine counterMachine counterControl
def initial (xs : List Bool) := Sequential.leftState counterControl (setupStart xs)
def final (xs : List Bool) := Sequential.rightState (setupFinal xs).register (counterFinal xs)

theorem setup_handoff (xs : List Bool) :
    Sequential.transfer counterControl (setupFinal xs)=counterStart xs := handoff xs

theorem ordinary_run (xs : List Bool) :
    ∃t,t≤BinaryLoader.work xs 0+1024*(BinaryLoader.value xs 0+1)^4+5 ∧
      run machine (initial xs) t=final xs ∧
      machine.table[code (read (final xs))]=none := by
  obtain ⟨s,sbound,first,sstop⟩:=setup_run xs
  obtain ⟨t,tbound,last,tstop⟩:=counter_run xs
  have stop:setupMachine.table[code (read (run setupMachine (setupStart xs) s))]=none:=by
    simpa only [first] using sstop
  obtain ⟨u,bound,eq⟩:=Sequential.execute_by setupMachine counterMachine counterControl counterControl
    (setupStart xs) s t stop
  simp only [first,setup_handoff,last] at eq
  refine ⟨u,by omega,eq,?_⟩
  rw [machine,final,Sequential.right_stopped]
  exact tstop

theorem output (xs : List Bool) (z : ℤ) (h : Fin 2) :
    (final xs).tape 13 z h=CounterBank.digits
      (Streaming.sym none (CounterBank.graphCode (BinaryLoader.value xs 0)) z) h := by
  change (CounterBank.final (BinaryLoader.value xs 0)).tape (Fin.last 12) z h=_
  exact CounterBank.final_output _ _ _

theorem original_heads (xs : List Bool) (i : Fin 14) : (initial xs).head i=0 := by
  fin_cases i <;> rfl

theorem original_control (xs : List Bool) : (initial xs).register=(initial []).register := rfl

theorem original_tapes (xs : List Bool) (i : Fin 14) (z : ℤ) (h : Fin 2) :
    (initial xs).tape i z h=if i=0 then BinaryLoader.input xs z h else false := by
  fin_cases i <;> rfl

theorem binary_run (N : ℕ) :
    ∃t,t≤N.size*(4*N+3)+1024*(N+1)^4+5 ∧
      run machine (initial (BinaryLoader.binary N)) t=final (BinaryLoader.binary N) ∧
      machine.table[code (read (final (BinaryLoader.binary N)))]=none ∧
      ∀z h,(final (BinaryLoader.binary N)).tape 13 z h=
        CounterBank.digits (Streaming.sym none (CounterBank.graphCode N) z) h := by
  obtain ⟨t,bound,actual,stopped⟩:=ordinary_run (BinaryLoader.binary N)
  rw [BinaryLoader.binary_value] at bound
  refine ⟨t,bound.trans (by have h:=BinaryLoader.binary_work N;omega),actual,stopped,?_⟩
  intro z h
  simpa only [BinaryLoader.binary_value] using output (BinaryLoader.binary N) z h

#print axioms ordinary_run
#print axioms binary_run
end Paper7.DNNF.Explicit.Generation
