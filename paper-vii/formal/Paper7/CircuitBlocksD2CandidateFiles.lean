import Paper7.CircuitBlocksD2WholeWord
import Paper7.NativeDfsRawParameterFields
import Paper7.NativeDfsRawFiles
import Paper7.NativeDfsFileOperations

/-! Build each D2 candidate's actual unary metadata and raw request from the
original caller. The candidate's primality and all public fields are measured
from the ordinary file; the signed local program is passed on unchanged. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream PermissionBareRecordRelation NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
structure Source where
  B:ℕ
  M:ℕ
  l:ℕ
  r:ℕ
  raw:Word
def params_ (u:Source):=commandArgs u.B u.M u.l u.r u.raw.length
def bare (u:Source):=Fields.bits (Batch.original u.B u.M u.l u.r u.raw)
def N (u:Source):=NativeD2ReplySource.count u.B
def batchInput (u:Source):=Files.pair (bare u) (tally (N u))
structure Item where
  u:Source
  q:ℕ
def request (j:Item):=Files.pair (bare j.u) (tally j.q)
def candidate (j:Item):=Fields.bits (Batch.source j.u.M j.u.l j.u.r j.q j.u.raw)
def coords (j:Item):Fin 4→ℕ:=![j.u.M,j.u.l,j.u.r,j.q]
def digits (j:Item):=j.u.M+1
def cols (j:Item):=1+(j.u.l+j.u.r)*(j.q-2)
theorem field_ (i:Fin 5):Prints bare (fun u=>tally (params_ u i)):=
  raw_field params_ Source.raw (by decide) i
theorem raw:Prints bare Source.raw:=rawPayload (by decide:5≤252) params_ Source.raw (.var 4) (fun _=>rfl)
theorem initial:Prints bare batchInput:=by
  have lim:=rawTerm (by decide:5≤252) params_ Source.raw ((cutoff (.var 0)).plus (.constant 1))
  exact (copy bare).both (lim.congr (fun u=>congrArg tally (by change (cutoff (.var 0)).eval (params_ u)+1=N u;rw [cap_];rfl)))
theorem read_ (i:Fin 4):Prints request (fun j=>tally (coords j i)):=by
  fin_cases i
  · exact (copy request).first.then_ ((field_ 1).reindex Item.u)
  · exact (copy request).first.then_ ((field_ 2).reindex Item.u)
  · exact (copy request).first.then_ ((field_ 3).reindex Item.u)
  · exact (copy request).second
theorem precision:Prints request (fun j=>tally (digits j)):=(read_ 0).successor
theorem width_:Prints request (fun j=>tally (cols j)):=
  (Files.term request (by decide:4≤252) coords read_ (rootLength (.var 1) (.var 2) (.var 3))).congr
    (fun j=>congrArg tally (length_ _ _ _ (coords j)))
theorem tagged:Prints request (fun j=>[odd j.q]):=by
  have flag:Prints tally (fun q=>[odd q]):=by
    apply primitive _ _ (put (.pure_ (NativePrimeTrialFormula.oddTest (.var 0))))
    intro q;dsimp only;rw [one_];simp only [Rel.holds,NativePrimeTrialFormula.odd_,Term.eval,tally,List.length_replicate,odd]
  exact (read_ 3).then_ (flag.reindex Item.q)
theorem formed:Prints request candidate:=by
  apply Files.frame request (by decide:6≤252) (fun j=>numbers j.u.M j.u.l j.u.r j.q) (fun j=>j.u.raw)
  · intro i;fin_cases i
    · exact read_ 0
    · exact read_ 1
    · exact read_ 2
    · exact read_ 3
    · exact precision
    · exact width_
  · exact (copy request).first.then_ (raw.reindex Item.u)

def incoming (j:Item) (f:ℕ→ℕ):=lowFile (digits j) (cols j) f
def emitted (j:Item) (f:ℕ→ℕ):=Scratch.Map.record (NativeMoment.indexFile (digits j) (cols j) f)
def saved (z:Item×(ℕ→ℕ)):=Files.pair (incoming z.1 z.2) (request z.1)

theorem returned:Prints saved (fun z=>emitted z.1 z.2):=by
  let ns:=fun z:Item×(ℕ→ℕ)=>NativeD2ReplySource.parameters (digits z.1) (cols z.1) 1
  have old:Prints saved (request∘Prod.fst):=(copy saved).second
  have sub:=Files.frame saved (by decide:3≤252) ns (fun z=>incoming z.1 z.2) (by
    intro i;fin_cases i
    · exact old.then_ (precision.reindex Prod.fst)
    · exact old.then_ (width_.reindex Prod.fst)
    · exact constant _ [true]) (copy saved).first
  obtain ⟨D,o,F,A,e,clock,write⟩:=ground_row
  have code:Prints saved (fun z=>NativeMoment.indexFile (digits z.1) (cols z.1) z.2):=by
    apply sub.raw clock;intro z
    have eq:=write (digits z.1) (cols z.1) 1 (incoming z.1 z.2) z.2 (by decide) (lowFile_fields (digits z.1) (cols z.1) z.2)
    exact (congrArg Fields.bits eq).trans (Fields.bits_word _)
  exact (code.then_ (substitute _ (fun b=>[true,b]))).append (constant _ [false])

end Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.initial
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.tagged
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.formed
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.returned
