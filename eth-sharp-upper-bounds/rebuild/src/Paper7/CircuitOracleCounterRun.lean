import Paper7.CircuitOracleCounterHardware

/-! The complete hardware simulation from the ordinary binary input.
A one-step initialization installs all counter origin markers. Every
subsequent instruction takes exactly one physical oracle-machine step,
including submission of the already written ordered query string. -/

namespace Paper7.CircuitLanguages.Relativized.Counter
open WordSimulation.MultiTape

theorem start_tape (c : Code r p) (x : ReductionLanguages.Input) (j : Fin (TapeCount r)) (z : ℤ) (b : Fin 2) :
    ((machine c).initial x).tape j z b=if j=0 then RawWriter.sourceCell x z b else false := by
  by_cases eq : j=0
  · subst j
    simp [Machine.initial,WordSimulation.MultiTape.initial,initialCell,RawWriter.sourceCell,Machine.source,seedValue]
    split_ifs <;> simp_all
  · simp [Machine.initial,WordSimulation.MultiTape.initial,initialCell,Machine.source,seedValue,eq]

theorem initialized (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) :
    (machine c).tick A 0 ((machine c).initial x)=physical x (zeroState c) := by
  let C := (machine c).initial x
  rw [Machine.tick,command,select]
  change applyAction (prepare c (WordSimulation.MultiTape.read C)) C=_
  apply ReductionLanguages.config_ext
  · rfl
  · funext j
    change 0+displacement 1=_
    refine Fin.cases rfl (fun j => ?_) j
    exact Fin.cases rfl (fun _ => rfl) j
  · funext j z b
    refine Fin.cases ?_ (fun j => ?_) j
    · change (if z=0 then C.tape 0 0 b else C.tape 0 z b)=RawWriter.sourceCell x z b
      by_cases zero : z=0 <;> simp [C,zero,start_tape]
    · refine Fin.cases ?_ (fun j => ?_) j
      · change (if z=0 then C.tape (port r) 0 b else C.tape (port r) z b)=false
        simp [C,start_tape,port]
      · change (if z=0 then sentinel 0 b else C.tape j.succ.succ z b)=sentinel z b
        by_cases zero : z=0 <;> simp [C,start_tape,zero,sentinel]

theorem reverse_output (w : Word) :
    List.ofFn (fun j : Fin w.length => outTape w (j.val:ℤ) 0)=w.reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_ofFn]
    exact Option.some.inj ((digit w ⟨i,by simpa using h1⟩).trans (List.getElem?_eq_getElem h2))

theorem address (c : Code r p) (x : ReductionLanguages.Input) (s : State r p) (elapsed : ℕ) (space : s.reversed.length≤elapsed) :
    (machine c).scan (physical x s) 0 elapsed=s.reversed.reverse := by
  have blankCell : (physical x s).tape (machine c).port ((0+s.reversed.length:ℕ):ℤ) 1=false := by
    change outTape s.reversed _ 1=false
    apply blank
    simp
  rw [←Nat.add_sub_of_le space,(machine c).scan_blank _ 0 _ _ blankCell,←reverse_output s.reversed]
  apply RawWriter.scan_ofFn
  · intro j
    change outTape s.reversed ((0+j.val:ℕ):ℤ) 1=true
    simpa only [Nat.zero_add] using present s.reversed j
  · intro j
    change outTape s.reversed ((0+j.val:ℕ):ℤ) 0=_
    rw [Nat.zero_add]

theorem one_step (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p) (elapsed : ℕ)
    (space : s.reversed.length≤elapsed) :
    (machine c).tick A elapsed (physical x s)=physical x (tick c x A s) := by
  rw [Machine.tick,program_command,tick]
  cases op : c.fetch s.pc (snapshot x s) with
  | stop => rfl
  | move e => exact edit_exact ..
  | ask no yes =>
    rw [address _ _ _ _ space]
    cases v : A s.reversed.reverse <;> exact retained ..

theorem step_bytes (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p) :
    (tick c x A s).reversed.length≤s.reversed.length+1 := by
  rw [tick]
  split
  · omega
  · next e _ => cases h : e.emit <;> simp [edit,h,emit]
  · exact Nat.le_succ _

theorem capacity (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (t : ℕ) :
    (steps c x A (zeroState c) t).reversed.length≤t := by
  induction t with
  | zero => rfl
  | succ t ih => exact (step_bytes c x A _).trans (Nat.succ_le_succ ih)

theorem compiled (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (t : ℕ) :
    (machine c).execute A 0 ((machine c).initial x) (t+1)=physical x (steps c x A (zeroState c) t) := by
  induction t with
  | zero => exact initialized c x A
  | succ t ih =>
    rw [Machine.execute_add,ih]
    apply one_step
    exact (capacity c x A t).trans (by omega)

theorem readout (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (t : ℕ)
    (halt : let s := steps c x A (zeroState c) t; c.fetch s.pc (snapshot x s)=.stop) :
    let s := (machine c).execute A 0 ((machine c).initial x) (t+1)
    (machine c).command s=.halt ∧ (machine c).readout s=decide ((steps c x A (zeroState c) t).pc=c.accepting) := by
  dsimp only
  rw [compiled]
  have stop : (machine c).command (physical x (steps c x A (zeroState c) t))=.halt := by
    rw [program_command,halt]
  rw [Machine.readout,stop]
  exact ⟨rfl,by simp [machine,physical,control,eq_comm]⟩

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.compiled
#print axioms Paper7.CircuitLanguages.Relativized.Counter.readout
