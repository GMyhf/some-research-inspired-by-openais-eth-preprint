import Paper7.NativeBooleanUniformCompiler
import Paper7.NativeBooleanStandardCounts
import Paper7.CircuitLanguageShortWitness

/-! One accepting control bit of the actual paired verifier is the
single output of an explicit, immutable width-one Boolean circuit. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter UniformTableau
open ReductionLanguages NativeBoolean

def clock (V : Verifier):Term 1:=Fixed.polynomial V.coefficient V.degree
def address (V : Verifier):Term 1:=
  let D:=V.decider
  let n:=Fixed.lengthTerm
  let T:=clock V
  let W:=UniformTableau.memWidth D.machine D.control n T
  (W.minus (.constant 1)).minus (regTerm (baseTerm D.q D.k 2 n T (window n T)) D.accept)
def ops (V : Verifier) (n : ℕ):=
  NativeBoolean.complete (Fixed.gates V.decider.machine V.decider.control (clock V) n) [(address V).eval (Fixed.values n)]
@[irreducible] def writer (V : Verifier):Printer Symbol 1:=
  let D:=V.decider
  NativeBoolean.fullPrinter Fixed.lengthTerm (UniformTableau.memWidth D.machine D.control Fixed.lengthTerm (clock V))
    (UniformTableau.program D.machine D.control Fixed.lengthTerm (clock V)) (.constant 1) (address V).up

theorem body_written (V : Verifier) (n : ℕ):(writer V).text (Fixed.values n)=NativeBoolean.file (ops V n):=by
  unfold writer
  have h:=NativeBoolean.full_printed Fixed.lengthTerm
    (UniformTableau.memWidth V.decider.machine V.decider.control Fixed.lengthTerm (clock V))
    (UniformTableau.program V.decider.machine V.decider.control Fixed.lengthTerm (clock V))
    (.constant 1) (address V).up (Fixed.values n)
  simpa only [NativeBoolean.positions,Term.eval,List.range_one,List.map_cons,List.map_nil,Term.lifted] using h

theorem position_ (V : Verifier) (n : ℕ):(address V).eval (Fixed.values n)=
    Fixed.space V.decider.machine V.decider.control (clock V) n-1-
    Fixed.addr (k:=V.decider.k) (clock V) n (.inl V.decider.accept):=by
  simp only [address,Term.minus,Term.eval,Bin.eval,reg_value,base_value,Fixed.addr,reg_loc];rfl

theorem legal (V : Verifier) (n : ℕ):Valid (18*(n+1)) (ops V n):=by
  let D:=V.decider
  let T:=clock V
  let W:=Fixed.space D.machine D.control T n
  let gs:=Fixed.gates D.machine D.control T n
  apply complete_valid (n+1) gs (RelativeSSA.raw_valid n W (Fixed.rowsFor D.machine D.control T n))
  intro i hi;obtain rfl:=List.mem_singleton.mp hi
  rw [position_]
  have room:= (Fixed.below_space D.machine D.control T n).1
  have len:gs.length=(W-n)+W*(Fixed.rowsFor D.machine D.control T n).length:=by
    simp only [gs,Fixed.gates,RelativeSSA.rawGates,List.length_append,RelativeSSA.padding,List.length_replicate,RelativeSSA.size,W]
  rw [len]
  change W-1-_<n+1+((W-n)+W*_);omega

theorem value {R : Type} [Ring R] (V : Verifier) (x : Input):
    NativeBoolean.run (ops V x.1) (NativeBoolean.initial (R:=R) (inputPorts x.1) x.2) 0=
    NativeBoolean.bit ((MultiTape.run V.decider.machine (V.decider.initial x) (V.coefficient*(x.1+1)^V.degree)).register V.decider.accept):=by
  change NativeBoolean.run (NativeBoolean.complete _ [_]) _ 0=_
  rw [NativeBoolean.complete,NativeBoolean.run_append,NativeBoolean.pack_value]
  simp only [List.foldl_cons,List.foldl_nil,zero_add]
  rw [position_]
  have h:=NativeBoolean.original_final_bit (R:=R) V.decider.machine V.decider.control (clock V) x.1 x.2 (.inl V.decider.accept)
  simpa only [clock,Fixed.polynomial_value,UniformTableau.pin] using h

theorem accepted (V : Verifier) (x : Input):
    NativeBoolean.Evaluation.valueOne x.1 (ops V x.1) x.2=1↔Accepts V.decider x:=by
  have pad:=clocked_answer V.decider (Accepts V.decider) _ (accepts_clock V.decider _ V.halts) x
  change NativeBoolean.run _ _ _=1↔_
  rw [value]
  apply Iff.trans _ pad.2
  cases b:(MultiTape.run V.decider.machine (V.decider.initial x) (V.coefficient*(x.1+1)^V.degree)).register V.decider.accept <;> simp [NativeBoolean.bit]
  decide

end Paper7.CircuitLanguages.Preparation.CountCompiler
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.legal
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.accepted


