import Paper7.CircuitOracleCounterPieces
import Paper7.WordMultiTapeOpenRewind
import Paper7.WordMultiTapeComposition
import Paper7.WordMultiTapeEmbedding

/-! The standard-machine preparation path for short NP queries. Removing
a fixed-false oracle gives an ordinary transition table on the identical
physical tapes. A compiled counter printer returns the entire real
output tape and all head positions when it halts. -/
namespace Paper7.CircuitLanguages.Preparation
open Relativized Counter WordSimulation.MultiTape

def eraseCommand : Relativized.Command q k→Option (Action q k 2)
  | .halt => none
  | .localOp a => some a
  | .ask no _ => some no

def erase (M : Relativized.Machine q k) : WordSimulation.MultiTape.Machine q k 2 :=
  ⟨M.table.map eraseCommand⟩

theorem erased_table (M : Relativized.Machine q k) (C : Config q k 2) :
    (erase M).table[code (read C)]=eraseCommand (M.command C) := by
  simp [erase,Relativized.Machine.command]

theorem erased_tick (M : Relativized.Machine q k) (C : Config q k 2) (now : ℕ) :
    M.tick (fun _ => false) now C=step (erase M) C := by
  cases h : M.command C with
  | halt =>
    rw [Relativized.Machine.tick,h,halted _ _ (by rw [erased_table,h];rfl)]
  | localOp a | ask a b =>
    rw [Relativized.Machine.tick,step,result,erased_table,h]
    rfl

theorem erased_execute (M : Relativized.Machine q k) (C : Config q k 2) (t now : ℕ) :
    M.execute (fun _ => false) now C t=run (erase M) C t := by
  induction t generalizing C now with
  | zero => rfl
  | succ t ih =>
    rw [Relativized.Machine.execute,ih,erased_tick,Nat.add_comm t 1,Sequential.run_add]
    rfl

def binary (M : Relativized.Machine q k) : ReductionLanguages.Decider := ⟨q,k,erase M,M.control,M.accept⟩

theorem initial (M : Relativized.Machine q k) (x : ReductionLanguages.Input) :
    (binary M).initial x=M.initial x := rfl

theorem printed {a : Piece r} {x : ReductionLanguages.Input} {s : Data r} {L : ℕ}
    (path : Runs a x (fun _ => false) Data.empty s L) :
    let M := Counter.machine a.code
    ∃t≤L+1,∃i,run (erase M) ((binary M).initial x) t=physical x (s.atPC i) ∧
      (erase M).table[code (read (physical x (s.atPC i)))]=none := by
  obtain ⟨i,n,le,wrote,stopped⟩ := path
  have fromZero : steps a.code x (fun _ => false) (zeroState a.code) n=s.atPC i := wrote
  refine ⟨n+1,by omega,i,?_,?_⟩
  · rw [initial,←erased_execute _ _ _ 0,compiled,fromZero]
  · rw [erased_table,program_command]
    simp only [show (s.atPC i).pc=i from rfl,stopped]
    rfl

theorem left_blank (w : Word) (z : ℤ) (left : z<0) (b : Fin 2) : outTape w z b=false := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have ne : z≠(xs.length:ℤ) := by omega
    simpa only [outTape,if_neg ne] using ih

theorem output_cells (w : Word) (z : ℤ) (b : Fin 2) :
    outTape w.reverse z b=Relativized.RawWriter.sourceCell (Fields.word w) z b := by
  by_cases neg : z<0
  · rw [left_blank _ _ neg]
    simp [Relativized.RawWriter.sourceCell,neg]
  let t := z.toNat
  have atNat : (t:ℤ)=z := Int.toNat_of_nonneg (by omega)
  rw [←atNat]
  by_cases inside : t<w.length
  · have small : t<w.reverse.length := by simpa using inside
    let i : Fin w.reverse.length := ⟨t,small⟩
    have h := digit w.reverse i
    rw [List.reverse_reverse,List.getElem?_eq_getElem inside,Option.some.injEq] at h
    fin_cases b
    · simpa [Fields.word,RawWriter.sourceCell,inside,i] using h
    · simpa [Fields.word,RawWriter.sourceCell,inside,i] using present w.reverse i
  · rw [blank _ _ (by simpa using show (w.length:ℤ)≤t by omega)]
    simp [RawWriter.sourceCell,Fields.word,inside]

end Paper7.CircuitLanguages.Preparation
#print axioms Paper7.CircuitLanguages.Preparation.printed
#print axioms Paper7.CircuitLanguages.Preparation.output_cells
