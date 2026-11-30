import Paper7.NativeFamilyClosedQuery
import Paper7.NativePublicQueryBinaryOutput
import Paper7.NativeBooleanCopyPrinter

/-! One standard ordinary transducer generates the complete closed
query from measured public parameters and actual public source bits.
The file contains the real clocked-machine body and no private advice. -/
namespace Paper7.NativeFamilyClosedQuery
open NativeBoolean WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def header (n:Term k):Printer Symbol (k+1):=
  append (unary n.up .tick .divider)
    (append (unary (.constant 1) .tick .divider) (text (List.replicate 18 (.literal false))))
@[irreducible] def bodyPrinter (F:Family k) (n z:Term k) (C e:ℕ):Printer Symbol (k+1):=
  fullPrinter (totalT n) (FamilyTableau.memWidth F params (totalT n) (supportT n z) (clockT C e))
    (FamilyTableau.program F params (totalT n) (supportT n z) (clockT C e))
    (.constant 1) (FamilyTableau.outputAddress F params (totalT n) (supportT n z) (clockT C e) z.up).up
@[irreducible] def trailer (F:Family k) (n z:Term k) (C e:ℕ):Printer Symbol (k+1):=
  append (Specialize.copyPrinter (.var (Fin.last k)) n.up) (bodyPrinter F n z C e)

theorem body_printed (F:Family k) (n z:Term k) (C e:ℕ) (v:Fin k→ℕ) (pre:List Bool):
    (bodyPrinter F n z C e).text (values v pre)=NativeBoolean.file (description F n z C e v pre).body:=by
  rw [bodyPrinter]
  have h:=full_printed (totalT n) (FamilyTableau.memWidth F params (totalT n) (supportT n z) (clockT C e))
    (FamilyTableau.program F params (totalT n) (supportT n z) (clockT C e))
    (.constant 1) (FamilyTableau.outputAddress F params (totalT n) (supportT n z) (clockT C e) z.up).up (values v pre)
  simpa only [positions,Term.eval,List.range_one,List.map_cons,List.map_nil,Term.lifted] using h

theorem header_printed (n:Term k) (v:Fin k→ℕ) (pre:List Bool):
    (header n).text (values v pre)=numeral (n.eval v)++numeral 1++List.replicate 18 (.literal false):=by
  simp only [header,append,unary_value,text_value,Term.eval,values,Term.lifted,numeral,List.append_assoc]

theorem trailer_printed (F:Family k) (n z:Term k) (C e:ℕ) (v:Fin k→ℕ) (pre:List Bool):
    (trailer F n z C e).text (values v pre)=NativeBoolean.file (Specialize.copyBlock pre.length (n.eval v))++
      NativeBoolean.file (description F n z C e v pre).body:=by
  rw [trailer]
  simp only [append,Specialize.copy_printed,Term.eval,values,extend,Fin.lastCases_last,Term.lifted]
  rw [show extend v pre.length=values v pre from rfl,body_printed]

theorem spelling (F:Family k) (n z:Term k) (C e:ℕ) (v:Fin k→ℕ) (pre:List Bool):
    ParameterStream.output (header n) (trailer F n z C e) v pre=(closed F n z C e v pre).write:=by
  rw [ParameterStream.output]
  change (header n).text (values v pre)++_++(trailer F n z C e).text (values v pre)=_
  rw [header_printed,trailer_printed]
  have joined (as bs:List Op):NativeBoolean.file (as++bs)=NativeBoolean.file as++NativeBoolean.file bs:=List.flatMap_append
  simp only [closed,Description.write,Specialize.specialized,Specialize.prelude_spelling,
    joined,Specialize.public_file,List.append_assoc]

theorem binary_printed (F:Family k) (hk:k≤123) (n z:Term k) (C e:ℕ):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A d:ℕ,PrintsWithin D o f (fun x=>A*(x+1)^d) ∧
      ∀(v:Fin k→ℕ) (pre:List Bool),
        f (ParameterStream.binarySource hk v pre)=BinaryCode.query (closed F n z C e v pre):=by
  let H:=header n;let T:=trailer F n z C e
  obtain ⟨K,h,clock⟩:=ParameterStream.binary_clock H T hk
  let P:=ParameterStream.binaryFamily H T hk K h
  let s:=ParameterStream.binarySelection H T hk K h
  obtain ⟨A,d,physical⟩:=FamilyFile.files P s
  refine ⟨FamilyFile.transducer P s,FamilyFile.output P s,
    (fun x=>Fields.word (FamilyFile.original P s x)),A,d,physical,?_⟩
  intro v pre
  obtain ⟨t,ht,done⟩:=clock v pre
  have words:ParameterStream.output H T v pre=(closed F n z C e v pre).write:=spelling F n z C e v pre
  have live:Symbol.blank∉ParameterStream.output H T v pre:=by
    rw [words];exact NativeArithmeticFile.Transpose.written_real _
  have bits:=ParameterStream.binary_output H T hk K h v pre t ht done live
  rw [words,←BinaryCode.bits_encoded] at bits
  have eq:=congrArg Fields.word bits
  rw [Fields.word_bits] at eq
  exact eq

#print axioms spelling
#print axioms binary_printed
end Paper7.NativeFamilyClosedQuery
