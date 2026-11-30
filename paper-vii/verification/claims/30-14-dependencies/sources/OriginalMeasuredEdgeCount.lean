import CP131.DiagonalSourceMeasures
import Paper7.NativeDfsRawParameterFields
import Paper7.NativeDfsFileTerms

namespace Paper7.DiagonalCompose.MeasuredEdges
open DefinitionalCNF PermissionDiagonalOrder
open NativeDfsControl.Files CircuitLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Signed where
  n : Nat
  cnf : CNF (Fin n)
  bounded : n ≤ (PermissionIndexedFile.write cnf).length

def Signed.raw (q : Signed) : Word := PermissionIndexedFile.write q.cnf
def Signed.measure (q : Signed) : Fin 4 → Nat :=
  ![q.n,q.cnf.length,total q.cnf,q.raw.length]

theorem measured : Prints Signed.raw (fun q =>
    Fields.bits (RawFamily.binarySource (by decide : 4≤252) q.measure q.raw)) := by
  obtain ⟨D,o,f,A,e,clock,_,actual⟩ := CP131.DiagonalMeasure.ordinary
  have pass : Prints Signed.raw (fun q => Fields.bits (Fields.word (Signed.raw q))) := (copy Signed.raw).congr (fun q => (Fields.bits_word _).symm)
  apply pass.raw clock
  intro q
  have he := actual q.cnf q.bounded
  exact congrArg Fields.bits he

theorem measureField (i : Fin 4) :
    Prints Signed.raw (fun q => tally (q.measure i)) :=
  measured.then_ (raw_field Signed.measure Signed.raw (by decide : 4≤252) i)

def cloneHits : Term 4 :=
  (Term.var 2).plus ((Term.constant 2).times ((Term.var 0).plus (Term.var 2)))
def unpadded : Term 4 := (Term.constant 2).times cloneHits

theorem exactUnpadded :
    Prints Signed.raw (fun q => tally (2*(total q.cnf+2*(q.n+total q.cnf)))) := by
  apply (term Signed.raw (by decide : 4≤252) Signed.measure measureField unpadded).congr
  intro q
  change tally (unpadded.eval q.measure) = _
  rw [unpadded,Term.times_value,cloneHits]
  change tally (2*((q.measure 2)+((Term.constant 2).times ((Term.var 0).plus (.var 2))).eval q.measure)) = _
  rw [Term.times_value]
  rfl

theorem exactV :
    Prints Signed.raw (fun q => tally ((q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))) := by
  let k : Term 4 := (Term.var 0).plus (Term.var 2)
  exact term Signed.raw (by decide : 4≤252) Signed.measure measureField
    ((k.plus (.var 1)).plus k)

theorem exactH :
    Prints Signed.raw (fun q => tally (1+(total q.cnf+2*(q.n+total q.cnf)))) := by
  apply (term Signed.raw (by decide : 4≤252) Signed.measure measureField
    ((Term.constant 1).plus cloneHits)).congr
  intro q
  change tally (1+ (q.measure 2 + ((Term.constant 2).times ((Term.var 0).plus (.var 2))).eval q.measure)) = _
  rw [Term.times_value]
  rfl

#print axioms measured
#print axioms measureField
#print axioms exactUnpadded
#print axioms exactV
#print axioms exactH
end Paper7.DiagonalCompose.MeasuredEdges
