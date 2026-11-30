import Paper7.NativeBooleanPreloadFormat
import Paper7.NativeBooleanPrinter

/-! The public-prefix prelude has a fixed physical printer. Its copy
addresses are calculated from actual parameter heads and loop indices. -/
namespace Paper7.NativeBoolean.Specialize
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def copyPrinter (p n : Term k) : Printer Symbol k :=
  forBound n (forBound (.constant 18)
    (let i : Term (k+2):=(Term.var (Fin.last k)).up
     let j : Term (k+2):=.var (Fin.last (k+1))
     let before:=((Term.constant 18).times ((p.up.up.plus i).plus (.constant 1))).plus j
     printBinary .add
       (before.plus ((Term.constant 18).times ((n.up.up.minus (.constant 1)).minus i)))
       (before.plus ((Term.constant 18).times n.up.up))))

theorem copy_printed (p n : Term k) (v : Fin k→ℕ) :
    (copyPrinter p n).text v=file (copyBlock (p.eval v) (n.eval v)):=by
  simp only [copyPrinter,repeated,binary_print,Term.eval,Term.lifted,
    Term.plus,Term.minus,Term.times_value,Bin.eval,extend,Fin.lastCases_last]
  simp only [copyBlock,file,List.flatMap_assoc,List.flatMap_map,record]

theorem public_file (pre : List Bool) :
    file (publicBlock pre)=List.replicate 18 (Symbol.literal false)++
      pre.flatMap (fun b=>List.replicate 18 (Symbol.literal b)):=by
  have repeated (r : ℕ) (b : Bool) :
      (List.replicate r [Symbol.literal b]).flatten=List.replicate r (Symbol.literal b):=by
    induction r with
    | zero=>rfl
    | succ r ih=>simp only [List.replicate_succ,List.flatten_cons,List.singleton_append,ih]
  simp only [publicBlock,file,List.flatMap_append,List.flatMap_assoc,
    List.flatMap_replicate,record,repeated]

#print axioms copy_printed
end Paper7.NativeBoolean.Specialize
