import Paper7.DNNFOriginalPublicJointBank
import Paper7.DNNFOriginalPublicRawBounds
import Paper7.WordMultiTapeUniformFamily

/-! A single polynomial-time ordinary device computes the simultaneous
directory, clause tables and normalized operands from finite field data.
Its measured unary lengths are bounded by file length plus mask count. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape.BagSource NativeBinary

def fixedGeometry : Geometry 6:=⟨.var 0,(Term.constant 8).times (.var 0),.var 1,.var 2,.var 3,.var 4,.var 5⟩
def measures (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) : Fin 6→ℕ:=
  ![originalSize s F w,addressWidth m,w,2^w,(postorder s).length,(paths s).length]

theorem exact_source (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) : Exact fixedGeometry (measures s F w) s F w:=by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  change 8*originalSize s F w≤((Term.constant 8).times (Term.var (0:Fin 6))).eval _
  rw [Term.times_value];rfl

theorem measures_bound (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):∀i,measures s F w i≤originalSize s F w+2^w:=by
  have addr:addressWidth m≤originalSize s F w:=by rw [size_eq];omega
  have width_:w≤originalSize s F w:=by rw [size_eq];omega
  have events: (postorder s).length≤originalSize s F w:=by
    rw [PrefixFile.counts,size_eq]
    exact (OriginExecution.event_limit s F).trans ((Nat.le_add_right (ClauseScan.inputLength s F) (addressWidth m)).trans (Nat.le_add_right ..))
  have bags:=(bag_events s).trans events
  intro i;fin_cases i
  · exact Nat.le_add_right .. 
  · exact addr.trans (Nat.le_add_right ..)
  · exact width_.trans (Nat.le_add_right ..)
  · exact Nat.le_add_left ..
  · exact events.trans (Nat.le_add_right ..)
  · exact bags.trans (Nat.le_add_right ..)

def outputTape (A : Family k) (v : Fin k→ℕ) (mem : ℤ→Bool) (t : ℕ):ℤ→Bool:=
  fun z=>(run A.machine (A.boot v mem) t).tape ((RecordSource.Physical.Producer.rear (k+A.recordPrinter.scratch)).slot 3) z 0
def stopped (A : Family k) (v : Fin k→ℕ) (mem : ℤ→Bool) (t : ℕ):=
  A.machine.table.get (MultiTape.code (MultiTape.read (run A.machine (A.boot v mem) t)))=none

theorem execute (A : Family k) : ∃C e : ℕ,∀v N,(∀i,v i≤N)→∀mem : ℤ→Bool,
    ∃t,t≤C*(N+1)^e ∧ outputTape A v mem t=rows 0 mem (A.rows v) ∧ stopped A v mem t:=by
  obtain ⟨C,e,all_⟩:=A.physical
  refine ⟨C,e,?_⟩
  intro v N bounds mem
  obtain ⟨t,ht,data,halt⟩:=all_ v N bounds mem
  exact ⟨t,ht,funext data,halt⟩

theorem measured : ∃C e : ℕ,∀{m : ℕ}(s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ),
    let v:=measures s F w
    let src:=memory (bytes (PrefixFile.envelope s F w))
    let A:=fixedGeometry.program
    ∃t,t≤C*(originalSize s F w+2^w+1)^e ∧
      Complete fixedGeometry v s F w src (outputTape A v src t) ∧ stopped A v src t:=by
  obtain ⟨C,e,hardware⟩:=execute fixedGeometry.program
  refine ⟨C,e,?_⟩
  intro m s F w
  let src:=memory (bytes (PrefixFile.envelope s F w))
  obtain ⟨t,ht,data,halt⟩:=hardware (measures s F w) _ (measures_bound s F w) src
  refine ⟨t,ht,?_,halt⟩
  rw [data]
  exact joint fixedGeometry _ s F w (exact_source s F w) src (fun _ _=>rfl)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.measured
