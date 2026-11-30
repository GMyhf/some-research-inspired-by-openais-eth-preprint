import Paper7.NativeBooleanOutputPrinter

/-! Complete arithmetic circuit packages declare their original
input count and common word precision before the uniquely parsed
operation stream. The output is the last arithmetic wire. -/

namespace Paper7.NativeBoolean

open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

structure Description where
  inputs : ℕ
  precision : ℕ
  body : List Op

def numeral (n : ℕ) : List Symbol:=List.replicate n .tick++[.divider]

def Description.write (D : Description) : List Symbol:=numeral D.inputs++numeral D.precision++file D.body

def readNumeral : ℕ→List Symbol→Option (ℕ×List Symbol)
  | n,.tick::xs=>readNumeral (n+1) xs
  | n,.divider::xs=>some (n,xs)
  | _,_=>none

def readDescription (xs : List Symbol) : Option Description:=do
  let (n,ys)←readNumeral 0 xs
  let (p,zs)←readNumeral 0 ys
  let ops←parse (.first 0) zs
  pure ⟨n,p,ops⟩

theorem numeral_read (n r : ℕ) (xs : List Symbol) :
    readNumeral r (numeral n++xs)=some (r+n,xs) := by
  induction n generalizing r with
  | zero=>rfl
  | succ n ih=>
    change readNumeral r ((List.replicate (n+1) .tick++[.divider])++xs)=_
    rw [List.replicate_succ,List.cons_append,List.cons_append,readNumeral]
    rw [show (List.replicate n Symbol.tick++[.divider])++xs=numeral n++xs from rfl,ih]
    congr 2
    omega

theorem description_read (D : Description) : readDescription D.write=some D := by
  simp [readDescription,Description.write,List.append_assoc,numeral_read,reads]

theorem contains_ops (ops : List Op) : ops.length≤(file ops).length := by
  induction ops with
  | nil=>rfl
  | cons op ops ih=>
    change ops.length+1≤(record op++file ops).length
    rw [List.length_append]
    cases op <;> simp only [record,binaryRecord,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil] <;> omega

def packaged (n p : Term k) (body : Printer Symbol k) : Printer Symbol k:=
  append (unary n .tick .divider) (append (unary p .tick .divider) body)

theorem package_printed (n p : Term k) (body : Printer Symbol k) (ops : List Op) (v : Fin k→ℕ)
    (right : body.text v=file ops) :
    (packaged n p body).text v=(Description.mk (n.eval v) (p.eval v) ops).write := by
  simp only [packaged,append,unary_value,right,Description.write,numeral,List.append_assoc]

#print axioms description_read

end Paper7.NativeBoolean
