import Paper7.CircuitLanguagePairPasses
import Paper7.CircuitOracleCountStreamsRun
import Mathlib.Data.List.Induction

namespace Paper7.CircuitLanguages.Relativized.WitnessEditor
open WordSimulation.MultiTape Counter

abbrev Medium:=ℤ→Fin 2→Bool
def media (w : Word):Medium:=outTape w.reverse
def glyphBit (b : Bool) (h : Fin 2):=if h=0 then b else true
def Written (xs ys : Word) (pos : ℤ) (b : Option Bool):Prop:=∀z h,
  (if z=pos then b.elim (media xs pos h) (fun a=>glyphBit a h) else media xs z h)=media ys z h

theorem unchanged (xs : Word) (i : ℤ):Written xs xs i none:=fun z h=>Streams.keep_cell (media xs) z i h
theorem appended (xs : Word) (b : Bool):Written xs (xs++[b]) xs.length (some b):=by
  intro z h;simp only [media,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,outTape,List.length_reverse,Option.elim_some,glyphBit]

theorem replace (pre tail : Word) (a b : Bool):Written (pre++a::tail) (pre++b::tail) pre.length (some b):=by
  induction tail using List.reverseRecOn with
  | nil=>
    intro z h;simp only [media,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,outTape,List.length_reverse,Option.elim_some,glyphBit]
    by_cases at_:z=(pre.length:ℤ) <;>simp [at_]
  | append_singleton tail u ih=>
    let x:=pre++a::tail
    let y:=pre++b::tail
    have sizes:x.length=y.length:=by simp [x,y]
    have past:pre.length<x.length:=by simp [x]
    have point (q : Word) (z : ℤ) (h : Fin 2):media (q++[u]) z h=if z=(q.length:ℤ) then glyphBit u h else media q z h:=by simp [media,outTape,glyphBit]
    intro z h
    change (if z=(pre.length:ℤ) then glyphBit b h else media (pre++a::(tail++[u])) z h)=media (pre++b::(tail++[u])) z h
    rw [show pre++a::(tail++[u])=x++[u] from by simp [x,List.append_assoc],
      show pre++b::(tail++[u])=y++[u] from by simp [y,List.append_assoc],point x,point y,←sizes]
    by_cases at_:z=(x.length:ℤ)
    · rw [if_pos at_,if_pos at_,if_neg (by omega)]
    · rw [if_neg at_,if_neg at_];exact ih z h

theorem observes (xs : Word) (i : ℕ) (h:i<xs.length):media xs i 1=true ∧ media xs i 0=xs[i]:=by
  rw [media,Preparation.output_cells,Preparation.output_cells];exact Preparation.PairMedia.present_bit xs i h
theorem right_blank (xs : Word):media xs xs.length 1=false:=by rw [media,Preparation.output_cells];exact Preparation.PairMedia.blank xs
theorem left_blank (xs : Word):media xs (-1) 1=false:=Preparation.left_blank _ _ (by decide) _
theorem before (pre : Word) (b : Bool) (rest : Word):media (pre++b::rest) pre.length 1=true ∧ media (pre++b::rest) pre.length 0=b:=by
  have h:=observes (pre++b::rest) pre.length (by simp)
  simpa only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero] using h

end Paper7.CircuitLanguages.Relativized.WitnessEditor
#print axioms Paper7.CircuitLanguages.Relativized.WitnessEditor.replace
