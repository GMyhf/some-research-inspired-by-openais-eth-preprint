import Paper7.DNNFExplicitGeneratorMachine
import Paper7.WordMultiTapeCounterCompact

namespace Paper7.DNNF.Explicit.Generation.CounterRuntime
open WordSimulation.MultiTape CounterCode

variable {Q : Type} {q : ℕ}

def controller (A : Streaming.Alphabet Q q) : Compiler Q CounterBank.Token q 1 :=
  ⟨A,CounterBank.digits,none⟩

def smallStart (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) (entry : Q) (N : ℕ) :=
  frame (controller A) P ((CounterBank.startStore N []).atPC entry)

def control (A : Streaming.Alphabet Q q) (entry : Q) := A.put entry

def start (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) (entry : Q) (xs : List Bool) :=
  Placement.fill counterLayout (Placement.Layout.refl 2) (sourceBackground xs _)
    (smallStart A P entry (BinaryLoader.value xs 0))

def body (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) : Machine q 14 2 :=
  Placement.machine counterLayout (Placement.Layout.refl 2) (CounterCode.machine (controller A) P)

def machine (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) (entry : Q) : Machine (7+q+1) 14 2 :=
  Sequential.machine setupMachine (body A P) (control A entry)

def initial (A : Streaming.Alphabet Q q) (entry : Q) (xs : List Bool) : Config (7+q+1) 14 2 :=
  Sequential.leftState (control A entry) (setupStart xs)

def endSmall (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) (exit : Q)
    (s : Stmt.Store CounterBank.Token 12) := frame (controller A) P (s.atPC exit)

def endLarge (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) (exit : Q)
    (xs : List Bool) (s : Stmt.Store CounterBank.Token 12) :=
  Placement.fill counterLayout (Placement.Layout.refl 2) (sourceBackground xs _) (endSmall A P exit s)

def final (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) (exit : Q)
    (xs : List Bool) (s : Stmt.Store CounterBank.Token 12) : Config (7+q+1) 14 2 :=
  Sequential.rightState (setupFinal xs).register (endLarge A P exit xs s)

theorem handoff (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) (entry : Q) (xs : List Bool) :
    Sequential.transfer (control A entry) (setupFinal xs)=start A P entry xs := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i z h
    fin_cases i
    all_goals
      simp [Sequential.transfer,setupFinal,prepared,Preset.paint,markRest,largeLoaded,Placement.fill,loaderLayout,
        Placement.Layout.refl,blank,Sequential.rightState,BinaryLoader.config,Cursors.frame,
        BinaryLoader.driver,BinaryLoader.physical,BinaryLoader.tapes,BinaryLoader.letter,
        counterLayout,sourceBackground,smallStart,CounterCode.frame,
        CounterCode.driver,CounterCode.physical,Stmt.Store.atPC,CounterBank.startStore,
        CounterCode.marks,CounterCode.origin,Streaming.sym,controller,CounterBank.digits]
      rfl

theorem vector_get {X : Type} {n : ℕ} (v : Vector X n) (i : Fin n) : v.get i=v[i] := rfl

theorem run (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) (entry exit : Q)
    (xs : List Bool) (t : ℕ) (s : Stmt.Store CounterBank.Token 12)
    (exec : WordSimulation.MultiTape.run (CounterCode.machine (controller A) P)
      (smallStart A P entry (BinaryLoader.value xs 0)) t=endSmall A P exit s)
    (halt : P exit=.halt) :
    ∃u,u≤BinaryLoader.work xs 0+5+t ∧
      WordSimulation.MultiTape.run (machine A P entry) (initial A entry xs) u=final A P exit xs s ∧
      (machine A P entry).table.get (code (read (final A P exit xs s)))=none := by
  have actual:WordSimulation.MultiTape.run (body A P) (start A P entry xs) t=endLarge A P exit xs s:=by
    rw [body,start,Placement.run_fill,exec]
    rfl
  have stop:(body A P).table.get (code (read (endLarge A P exit xs s)))=none:=by
    rw [vector_get]
    apply (Placement.stopped_exact counterLayout (Placement.Layout.refl 2)
      (CounterCode.machine (controller A) P) (endLarge A P exit xs s)).mpr
    simp only [endLarge,Placement.restrict_fill,endSmall,CounterCode.table,Stmt.Store.atPC,halt,stopped]
    rfl
  obtain ⟨v,bound,first,stopped⟩:=setup_run xs
  have sstop:setupMachine.table.get (code (read (WordSimulation.MultiTape.run setupMachine (setupStart xs) v)))=none:=by
    simpa only [first] using stopped
  obtain ⟨u,cap,eq⟩:=Sequential.execute_by setupMachine (body A P) (control A entry) (control A entry)
    (setupStart xs) v t sstop
  simp only [first,handoff A P entry xs,actual] at eq
  refine ⟨u,by omega,eq,?_⟩
  rw [vector_get] at stop ⊢
  exact (Sequential.right_stopped setupMachine (body A P) (control A entry)
    (setupFinal xs).register (endLarge A P exit xs s)).mpr stop

theorem output (A : Streaming.Alphabet Q q) (P : Program Q CounterBank.Token 12) (exit : Q)
    (xs : List Bool) (s : Stmt.Store CounterBank.Token 12) (z : ℤ) (h : Fin 2) :
    (final A P exit xs s).tape 13 z h=CounterBank.digits (Streaming.sym none s.out z) h := by
  change (endSmall A P exit s).tape (Fin.last 12) z h=_
  simp only [endSmall,frame,Cursors.frame,Fin.lastCases_last]
  rfl

theorem input_heads (A : Streaming.Alphabet Q q) (entry : Q) (xs : List Bool) (i : Fin 14) :
    (initial A entry xs).head i=0 := by fin_cases i <;> rfl

theorem input_tapes (A : Streaming.Alphabet Q q) (entry : Q) (xs : List Bool) (i : Fin 14) (z : ℤ) (h : Fin 2) :
    (initial A entry xs).tape i z h=if i=0 then BinaryLoader.input xs z h else false := by fin_cases i <;> rfl

theorem input_control (A : Streaming.Alphabet Q q) (entry : Q) (xs : List Bool) :
    (initial A entry xs).register=(initial A entry []).register := rfl

#print axioms handoff
#print axioms run
end Paper7.DNNF.Explicit.Generation.CounterRuntime
