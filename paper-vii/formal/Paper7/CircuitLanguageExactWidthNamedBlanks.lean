import Paper7.CircuitLanguageExactWidthNamedBank

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open NativeBoolean Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactOutput
def terminal_ : Symbol→Bool | .literal _ | .finish _=>true | _=>false
def paddingWords (B : ℕ) (s : Symbol):List (List Bool):=List.replicate (if terminal_ s then 6 else 7) (literalBytes B false)
theorem atom_present (h : List Symbol) (s : Symbol):(atom h s).isSome=terminal_ s:=by cases s <;>rfl
theorem count_files (xs hist : List Symbol):(decode hist xs).length=(xs.filter terminal_).length:=by
  induction xs generalizing hist with
  | nil=>rfl
  | cons s xs ih=>rw [decode,List.length_append,ih,List.filter_cons];cases s <;>simp [atom,terminal_,Nat.add_comm]
theorem idle_count (B : ℕ) (xs : List Symbol):
    xs.flatMap (paddingWords B)=List.replicate (xs.length*7-(xs.filter terminal_).length) (literalBytes B false):=by
  induction xs with
  | nil=>rfl
  | cons s xs ih=>
    have small: (xs.filter terminal_).length≤xs.length:=List.length_filter_le ..
    rw [List.flatMap_cons,ih,paddingWords,←List.replicate_add,List.filter_cons]
    congr 1
    cases terminal_ s <;>simp <;>omega

theorem physical_extra (D : Description) (B : ℕ):
    D.write.flatMap (paddingWords B)=List.replicate (extra D) (literalBytes B false):=by
  rw [idle_count,←count_files D.write [],decoded];rfl

def repeatedField (f : WitnessFields.Field k):ℕ→WitnessFields.Field k
  | 0=>WitnessFields.lit [] | n+1=>WitnessFields.append f (repeatedField f n)
theorem repeated_bytes (f : WitnessFields.Field k) (s : List Bool) (n : ℕ) (v : Fin k→ℕ) (m : ℤ→Bool)
    (fits:WitnessFields.Fits f v m s):WitnessFields.Fits (repeatedField f n) v m (List.replicate n s).flatten:=by
  induction n with | zero=>exact WitnessFields.literal [] v m | succ n ih=>rw [List.replicate_succ,List.flatten_cons];exact WitnessFields.appended fits ih

def terminalFlag (i : Term k):Formula k:=Formula.binary (· || ·) (lane_ i 2) (Formula.binary (· || ·) (lane_ i 3)
  (Formula.binary (· || ·) (lane_ i 4) (Formula.binary (· || ·) (lane_ i 5) (lane_ i 6))))
theorem flag_value (N w B i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known D N w B v m) (small:i.eval v≤N.eval v):
    (terminalFlag i).value v m=terminal_ (Streaming.sym .blank D.write (i.eval v)):=by
  simp only [terminalFlag,Formula.binary_value,lane_value D N i _ v m h.memory_ small]
  cases Streaming.sym .blank D.write (i.eval v) with
  | literal b=>cases b <;>rfl
  | finish k=>cases k <;>rfl
  | _=>rfl

def blankSlot (N B i j : Term k):Slot k:=
  let row:=literalField N B false
  WitnessRows.before (i.times (.constant 7)) N
    (choose (terminalFlag i) (WitnessRows.slot (repeatedField row 6) j) (WitnessRows.slot (repeatedField row 7) j)) skip
def blankRow (D : Description) (B i : ℕ):List Bool:=((D.write[i]?).map (paddingWords B)).getD [] |>.flatten

theorem blank_slot (N w B i j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known D N w B v m) (small:i.eval v≤N.eval v):
    (blankSlot N B i j).see v m=(blankRow D (B.eval v) (i.eval v))[j.eval v]?:=by
  rw [blankSlot,WitnessRows.before_value]
  have total_:N.eval v=D.write.length*7:=h.size_
  by_cases active:i.eval v<D.write.length
  · have within:(i.times (.constant 7)).eval v<N.eval v:=by rw [Term.times_value];change i.eval v*7<_;omega
    rw [if_pos within,see_choose,flag_value _ _ _ _ _ _ h small]
    have seen:Streaming.sym .blank D.write (i.eval v)=D.write[i.eval v]:=by simp [Streaming.sym,active]
    rw [seen,blankRow,List.getElem?_eq_getElem active];simp only [Option.map_some,Option.getD_some]
    have loop (n : ℕ):=WitnessRows.slot_value _ _ _ _ (repeated_bytes _ _ n v m (literal_value h false)) j
    cases live:terminal_ D.write[i.eval v] with
    | false=>simpa [paddingWords,live] using loop 7
    | true=>simpa [paddingWords,live] using loop 6
  · have outside:¬(i.times (.constant 7)).eval v<N.eval v:=by rw [Term.times_value];change ¬i.eval v*7<_;omega
    have missing:D.write[i.eval v]?=none:=List.getElem?_eq_none (Nat.le_of_not_gt active)
    rw [if_neg outside,see_skip,blankRow,missing];rfl

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.blank_slot
