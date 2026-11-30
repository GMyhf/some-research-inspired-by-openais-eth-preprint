import Paper7.CircuitOracleRawRun
import Mathlib.Data.List.OfFn

/-! Oracle verification on the established ordinary paired input.
The fixed verifier halts on all binary inputs in exactly length+2
steps. Every accepting witness of the specified width is unique. -/

namespace Paper7.CircuitLanguages.Relativized.RawWriter
open ReductionLanguages

theorem pair_word (x : Input) (y : Fin w→Bool) :
    false::List.ofFn (pair x y).2=raw (List.ofFn x.2) (List.ofFn y) := by
  change false::List.ofFn (Fin.append (Fin.snoc (fun _ : Fin x.1 => true) false) (Fin.append x.2 y))=_
  rw [List.ofFn_fin_append,List.ofFn_fin_append,List.ofFn_succ' (Fin.snoc (fun _ : Fin x.1 => true) false)]
  simp [raw,header,Fields.unary,List.ofFn_const,List.append_assoc,Fin.snoc_castSucc]

theorem clocked (A : Word→Bool) :
    Relativized.DecidesWithin machine A (fun z => A (false::List.ofFn z.2)=true) (fun m => m+2) := by
  intro x
  obtain ⟨halt,value⟩ := submitted A x
  exact ⟨x.1+2,le_rfl,halt,by rw [value]⟩

theorem witnesses (P : Scheme) (r : Raw→Bool) (w : ℕ→ℕ) (x : Input) :
    language (P.oracle r) w x ↔ ∃y : Fin (w x.1)→Bool,
      machine.readout (machine.execute (P.oracle r) 0 (machine.initial (pair x y)) ((pair x y).1+2))=true := by
  unfold language
  apply exists_congr
  intro y
  rw [(submitted _ _).2,pair_word]

theorem unique_witness {P : Scheme} (R : Stage.Regime P) (x : Input) (a b : Fin w→Bool)
    (yesA : machine.readout (machine.execute (P.oracle R.full) 0 (machine.initial (pair x a)) ((pair x a).1+2))=true)
    (yesB : machine.readout (machine.execute (P.oracle R.full) 0 (machine.initial (pair x b)) ((pair x b).1+2))=true) : a=b := by
  rw [(submitted _ _).2,pair_word] at yesA yesB
  exact Stage.unambiguous R x a b yesA yesB

end Paper7.CircuitLanguages.Relativized.RawWriter
#print axioms Paper7.CircuitLanguages.Relativized.RawWriter.clocked
#print axioms Paper7.CircuitLanguages.Relativized.RawWriter.unique_witness
