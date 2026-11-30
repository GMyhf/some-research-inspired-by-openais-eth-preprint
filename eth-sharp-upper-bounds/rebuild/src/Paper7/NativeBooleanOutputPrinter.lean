import Paper7.NativeBooleanPacking
import Paper7.NativeBooleanRawPrinter

/-! The same ordinary compiler prints an entire arithmetic output
word, including every Horner doubling and source-output reference. -/

namespace Paper7.NativeBoolean

open WordSimulation.MultiTape
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

theorem pack_rows_append (offset : ℕ) (xs ys : List ℕ) :
    packRows offset (xs++ys)=packRows offset xs++packRows (offset+2*xs.length) ys := by
  induction xs generalizing offset with
  | nil=>simp [packRows]
  | cons i xs ih=>
    simp only [List.cons_append,packRows,ih,List.append_assoc,List.length_cons]
    rw [show offset+2+2*xs.length=offset+2*(xs.length+1) from by omega]

theorem pack_rows_range (offset n : ℕ) (f : ℕ→ℕ) :
    packRows offset ((List.range n).map f)=
      (List.range n).flatMap (fun j=>[Op.add 0 0,.add 0 (offset+2*j+1+18*f j)]) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.map_append,pack_rows_append,ih,List.flatMap_append]
    simp only [List.map_cons,List.map_nil,List.length_map,List.length_range,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,packRows]

def positions (N : Term k) (address : Term (k+1)) (v : Fin k→ℕ) : List ℕ:=
  (List.range (N.eval v)).map (fun j=>address.eval (extend v j))

def outputReference (address : Term (k+1)) : Term (k+1):=
  ((Term.constant 18).times address).plus
    (((Term.constant 2).times (.var (Fin.last k))).plus (.constant 2))

theorem output_reference (address : Term (k+1)) (v : Fin k→ℕ) (j : ℕ) :
    (outputReference address).eval (extend v j)=1+2*j+1+18*address.eval (extend v j) := by
  simp only [outputReference,Term.plus,Term.eval,Bin.eval,Term.times_value,extend,Fin.lastCases_last]
  omega

def printPack (N : Term k) (address : Term (k+1)) : Printer Symbol k:=
  append (printConstant false)
    (forBound N (append (printBinary .add (.constant 0) (.constant 0))
      (printBinary .add (.constant 0) (outputReference address))))

theorem pack_printed (N : Term k) (address : Term (k+1)) (v : Fin k→ℕ) :
    (printPack N address).text v=file (pack (positions N address v)) := by
  simp only [printPack,append,printConstant,letter,repeated,binary_print,Term.eval,
    output_reference,pack,positions,pack_rows_range,file,List.flatMap_cons,record]
  congr 1
  simp only [List.flatMap_assoc,List.flatMap_cons,List.flatMap_nil,List.append_nil,record]

def fullPrinter (n W : Term k) (F : Family k) (N : Term k) (address : Term (k+1)) : Printer Symbol k:=
  append (rawPrinter n W F) (printPack N address)

theorem full_printed (n W : Term k) (F : Family k) (N : Term k) (address : Term (k+1)) (v : Fin k→ℕ) :
    (fullPrinter n W F N address).text v=
      file (complete (RelativeSSA.rawGates (n.eval v) (W.eval v) (F.rows v)) (positions N address v)) := by
  simp only [fullPrinter,append,raw_printed,pack_printed,complete,file,List.flatMap_append]

theorem full_generated (n W : Term k) (F : Family k) (N : Term k) (address : Term (k+1)) :
    ∃C d : ℕ,∀(v : Fin k→ℕ) (B : ℕ),(∀i,v i≤B)→
      ∃t,t≤C*(B+1)^d ∧
      let P:=fullPrinter n W F N address
      let M:=UnaryLoader.fromUnary (sourceCode P) digits .blank
      let S:=WordSimulation.MultiTape.run M (UnaryLoader.input (sourceCode P) (rawValues P.scratch v)) t
      let ops:=complete (RelativeSSA.rawGates (n.eval v) (W.eval v) (F.rows v)) (positions N address v)
      S.head (Fin.last (k+P.scratch))=((file ops).length:ℤ) ∧
      (∀z j,S.tape (Fin.last (k+P.scratch)) z j.castSucc=digits (Streaming.sym .blank (file ops) z) j) ∧
      M.table[code (read S)]=none ∧ parse (.first 0) (file ops)=some ops ∧ (file ops).length≤t :=
  printed_machine (fullPrinter n W F N address) _ (full_printed n W F N address)

#print axioms pack_printed
#print axioms full_generated

end Paper7.NativeBoolean
