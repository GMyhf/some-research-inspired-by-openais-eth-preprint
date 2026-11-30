import Paper7.CircuitLanguageExactWidthNamedStreak
import Paper7.CircuitOracleWitnessRowPlan

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open Relativized NativeBoolean WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactMemory
open WitnessFields CompactOutput CircuitEncoding.Code

def primaryCount (N w : Term k):Term k:=total N w
structure Known (D : Description) (N w B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):Prop where
  memory_:Ready (raw D) m ((capacity N).eval v) 0
  size_:N.eval v=fileLength D
  inputs_:w.eval v=D.inputs
  width_:B.eval v=width D.inputs (fileLength D+base D.inputs)

variable {k : ℕ} {D : Description} {N w B : Term k} {v : Fin k→ℕ} {m : ℤ→Bool}

theorem source_bound (D : Description):D.inputs≤fileLength D:=by
  have h:=BinaryCode.input_small D;change _≤D.write.length*7;omega
theorem count_value (h:Known D N w B v m):(total N w).eval v=fileLength D+base D.inputs:=by
  simp only [total,Term.plus,Term.eval,Bin.eval,Term.times_value,h.size_,h.inputs_,base];omega

theorem numeral (h:Known D N w B v m) (q : Term k) (small:q.eval v≤D.inputs+(fileLength D+base D.inputs)+1):
    Fits (number (capacity N) B q) v m (CircuitEncoding.Code.field (B.eval v) (q.eval v)):=by
  have room:=CircuitEncoding.Code.room D.inputs (fileLength D+base D.inputs)
  have wb:=source_bound D
  have fb:=Nat.log2_le_self (D.inputs+(fileLength D+base D.inputs)+2)
  have upper:B.eval v≤bits ((capacity N).eval v)+1:=by
    rw [h.width_,capacity_value,h.size_];unfold CircuitEncoding.Code.width bits base at *;omega
  apply computed h.memory_ _ _ _ upper
  · rw [h.width_];omega
  · rw [capacity_value,h.size_];unfold base bits at *;omega

def fields (N B : Term k) (header : List Bool) (a b : Term k):Field k:=
  append (append (lit header) (number (capacity N) B a)) (number (capacity N) B b)
theorem fields_value (h:Known D N w B v m) (header : List Bool) (a b : Term k)
    (a_:a.eval v≤D.inputs+(fileLength D+base D.inputs)+1)
    (b_:b.eval v≤D.inputs+(fileLength D+base D.inputs)+1):
    Fits (fields N B header a b) v m (header++CircuitEncoding.Code.field (B.eval v) (a.eval v)++CircuitEncoding.Code.field (B.eval v) (b.eval v)):=
  appended (appended (literal header v m) (numeral h a a_)) (numeral h b b_)

def literalField (N B : Term k) (b : Bool):=fields N B [false,false,b,false,false,false] (.constant 0) (.constant 0)
def unaryField (N B i : Term k):=fields N B [false,true,false,true,false,false] i (.constant 0)
def binaryField (N B w x y : Term k) (f : Bool→Bool→Bool):=fields N B
  [true,false,f false false,f false true,f true false,f true true] (w.plus x) (w.plus y)
def heading (N B w : Term k):=append (append (fill B true) (lit [false]))
  (append (number (capacity N) B w) (number (capacity N) B (total N w)))
theorem head_value (h:Known D N w B v m):
    Fits (heading N B w) v m (Fields.unary (B.eval v)++(CircuitEncoding.Code.field (B.eval v) D.inputs++CircuitEncoding.Code.field (B.eval v) (fileLength D+base D.inputs))):=by
  have a:=numeral h w (by rw [h.inputs_];omega)
  have b:=numeral h (total N w) (by rw [count_value h];omega)
  rw [h.inputs_] at a;rw [count_value h] at b
  exact appended (appended (filled _ _ _ _) (literal _ v m)) (appended a b)
theorem literal_value (h:Known D N w B v m) (b : Bool):
    Fits (literalField N B b) v m (literalBytes (B.eval v) b):=fields_value h _ _ _ (Nat.zero_le _) (Nat.zero_le _)
theorem unary_value (h:Known D N w B v m) (i : Term k) (small:i.eval v<D.inputs):
    Fits (unaryField N B i) v m ([false,true,false,true,false,false]++CircuitEncoding.Code.field (B.eval v) (i.eval v)++CircuitEncoding.Code.field (B.eval v) 0):=
  fields_value h _ _ _ (by omega) (Nat.zero_le _)
theorem binary_value (h:Known D N w B v m) (x y : Term k) (f : Bool→Bool→Bool)
    (xb:x.eval v≤fileLength D) (yb:y.eval v≤fileLength D):
    Fits (binaryField N B w x y f) v m (wireBytes (B.eval v) D.inputs f (x.eval v) (y.eval v)):=by
  have H:=fields_value h [true,false,f false false,f false true,f true false,f true true] (w.plus x) (w.plus y)
    (by change w.eval v+x.eval v≤_;rw [h.inputs_];omega) (by change w.eval v+y.eval v≤_;rw [h.inputs_];omega)
  simpa only [wireBytes,Term.plus,Term.eval,Bin.eval,h.inputs_] using H

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.binary_value
