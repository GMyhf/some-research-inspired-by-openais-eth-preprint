import Paper7.CircuitLanguageScratchMoves
import Paper7.CircuitOracleCountStreamsErase

/-! Source and export tapes of the repeated transducer. Each record
bit is framed by one marker; a separate delimiter also represents
empty records. No width or probability assumption enters this map. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter

def pairs (x : Word) := x.flatMap (fun b=>[true,b])
def record (x : Word) := pairs x++[false]
def records (xs : List Word) := xs.flatMap record
theorem pairs_size (x : Word) : (pairs x).length=2*x.length := by
  induction x with
  | nil=>rfl
  | cons b bs ih=>simp only [pairs,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at *;omega

def externalAt (q text : Word) (i j : ℤ) : Store (Fin 2) :=
  ⟨fun t=>if t=0 then i else j,fun t=>if t=0 then RawWriter.sourceCell (Fields.word q) else outTape text.reverse⟩
def files (q text : Word) (i : ℤ) := externalAt q text i text.length

theorem ex_move (q text : Word) (i j : ℤ) (dx dy : Fin 3) :
    change (externalAt q text i j) (external dx dy)=externalAt q text (i+displacement dx) (j+displacement dy) := by
  simp only [change,externalAt,external,Option.map_none]
  congr 1
  · funext a;fin_cases a <;>rfl
  · funext a z b;fin_cases a <;> apply Streams.keep_cell

theorem ex_write (q text : Word) (i : ℤ) (dx : Fin 3) (v : Bool) :
    change (files q text i) (external dx 2 (some v))=files q (text++[v]) (i+displacement dx) := by
  simp only [change,files,externalAt,external,List.length_append,List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one]
  congr 1
  · funext a;fin_cases a <;>rfl
  · funext a z b;fin_cases a
    · exact Streams.keep_cell _ _ _ _
    · change (if z=(text.length:ℤ) then dataBit v b else outTape text.reverse z b)=outTape (text++[v]).reverse z b
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,outTape,List.length_reverse]
      rfl

theorem raw_here (l t : Word) (v : Bool) : let m:=RawWriter.sourceCell (Fields.word (l++v::t)) (l.length:ℤ)
    m 0=v ∧ m 1=true := by
  have H:=at_cell (Fields.word (l++v::t)) l.length (by change l.length<(l++v::t).length;simp)
  simpa [Fields.word] using H

theorem raw_blank (q : Word) : RawWriter.sourceCell (Fields.word q) (q.length:ℤ) 1=false := after_cell _

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.ex_write
