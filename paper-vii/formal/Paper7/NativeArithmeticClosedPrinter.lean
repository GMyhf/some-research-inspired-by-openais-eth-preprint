import Paper7.NativeArithmeticClosedQuery
import Paper7.NativeBooleanCopyPrinter
import Paper7.NativeQueryStreamPhysical

/-! The concrete head and tail of the literalized threshold query.
Public weight bits are read by the same fixed scanner; the complete
clocked-machine body is emitted by its fixed symbolic printer. -/
namespace Paper7.NativeArithmeticFile.Threshold.Query
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open NativeBoolean

def header : Printer Symbol 5:=
  append (unary (.var 0) .tick .divider)
    (append (unary (.constant 1) .tick .divider) (text (List.replicate 18 (.literal false))))

@[irreducible] def bodyPrinter (C e : ℕ) : Printer Symbol 4:=
  fullPrinter inputTerm (FamilyTableau.memWidth verifier parameters inputTerm supportTerm (clockTerm C e))
    (FamilyTableau.program verifier parameters inputTerm supportTerm (clockTerm C e))
    (.constant 1) (FamilyTableau.outputAddress verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm).up

@[irreducible] def trailer (C e : ℕ) : Printer Symbol 5:=
  append (Specialize.copyPrinter (.var 4) (.var 0)) (pull Fin.castSucc (bodyPrinter C e))

theorem body_printed (C e w n g N : ℕ) :
    (bodyPrinter C e).text (values w n g N)=NativeBoolean.file (description C e w n g N).body:=by
  unfold bodyPrinter
  have h:=full_printed inputTerm (FamilyTableau.memWidth verifier parameters inputTerm supportTerm (clockTerm C e))
    (FamilyTableau.program verifier parameters inputTerm supportTerm (clockTerm C e))
    (.constant 1) (FamilyTableau.outputAddress verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm).up
    (values w n g N)
  simpa only [positions,Term.eval,List.range_one,List.map_cons,List.map_nil,Term.lifted] using h

theorem header_printed (v : Fin 4→ℕ) (pre : List Bool) :
    header.text (QueryStream.dimensions v pre)=
      numeral (v 0)++numeral 1++List.replicate 18 (.literal false):=by
  simp only [header,append,unary_value,text_value,Term.eval]
  rw [show QueryStream.dimensions v pre 0=v 0 from rfl]
  simp only [numeral,List.append_assoc]

theorem trailer_printed (C e w n g N : ℕ) (pre : List Bool) :
    (trailer C e).text (QueryStream.dimensions (values w n g N) pre)=
      NativeBoolean.file (Specialize.copyBlock pre.length (n+w))++
        NativeBoolean.file (description C e w n g N).body:=by
  unfold trailer
  simp only [append,Specialize.copy_printed,pull,Term.eval]
  have retained : QueryStream.dimensions (values w n g N) pre ∘ Fin.castSucc=values w n g N:=by
    funext i
    simp only [QueryStream.dimensions,extend,Function.comp_apply,Fin.lastCases_castSucc]
  rw [retained,body_printed]
  rfl

theorem closed_spelling (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) :
    QueryStream.output header (trailer C e) (values w n ps.length N) (publicFile w n ps)=
      (closedDescription C e w n ps N).write:=by
  rw [QueryStream.output,header_printed,trailer_printed]
  have joined (as bs : List Op) : NativeBoolean.file (as++bs)=NativeBoolean.file as++NativeBoolean.file bs:=List.flatMap_append
  simp only [closedDescription,Description.write,Specialize.specialized,Specialize.prelude_spelling,
    joined,Specialize.public_file,show values w n ps.length N 0=n+w from rfl,List.append_assoc]

#print axioms closed_spelling
end Paper7.NativeArithmeticFile.Threshold.Query
