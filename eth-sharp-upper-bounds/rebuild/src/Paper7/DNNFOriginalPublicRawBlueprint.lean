import Paper7.DNNFOriginalPublicRawSessions
import Paper7.DNNFOriginalPublicOriginUniform

/-! Both simulation clocks are source programs. They use the length of
the actual raw file and the number of mask rows. The local clock reserves
additional addressable cells for every sorted bag and every mask entry. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape.BagSource SourceTape.BagSource.ClauseScan

def clockTerm (x : Term d) : Fee→Term d
  | .fixed n=>.constant n | .input=>x | .add f g=>(clockTerm x f).plus (clockTerm x g) | .mul f g=>(clockTerm x f).times (clockTerm x g)

theorem clock_value (x : Term d) (f : Fee) (v : Fin d→ℕ) : (clockTerm x f).eval v=f.eval (x.eval v):=by
  induction f with | fixed=>rfl | input=>rfl | add f g h k=>simp only [clockTerm,Term.plus,Term.eval,Bin.eval,Fee.eval,h,k]
                   | mul f g h k=>simp only [clockTerm,Term.times_value,Fee.eval,h,k]

def structureReader:=Reader.mk PrefixFile.combined (PrefixFile.originalInput []).register parserPort
set_option maxRecDepth 8192 in
def localReader:=Reader.mk LocalScanner.machine (LocalScanner.boot []).register tablePort

def widthCost (n : Term d) : Term d:=
  let u:=n.plus (.constant 2)
  (.constant 100 : Term d).times (u.times u)

def spare (n masks : Term d) : Term d:=
  let u:=(n.plus masks).plus (.constant 2)
  let v:=u.times u
  (.constant 100 : Term d).times (v.times v)

def localCost (n masks : Term d) : Term d:=
  (clockTerm ((n.plus masks).plus (.constant 1)) LocalScanner.bill).plus (spare n masks)

def originalSize (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=(PrefixFile.envelope s F w).length

theorem size_eq (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) : originalSize s F w=inputLength s F+addressWidth m+w:=by
  simp only [originalSize,PrefixFile.envelope,Raw.file,List.length_append,List.length_replicate,List.length_map]
  change addressWidth m+w+inputLength s F=_;omega

theorem first_clock (n : Term d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (h:n.eval v=originalSize s F w) :
    OriginExecution.setupCost s F w≤(widthCost n).eval v ∧ (postorder s).length≤(widthCost n).eval v:=by
  have amount:=(OriginExecution.fee s F w).1
  have events:=OriginExecution.event_limit s F
  change (preorder s).length≤ inputLength s F at events
  change OriginExecution.setupCost s F w+3≤100*(inputLength s F+addressWidth m+w+1+1)^2 at amount
  simp only [widthCost,Term.times_value,Term.plus,Term.eval,Bin.eval,h,size_eq]
  rw [PrefixFile.counts];rw [pow_two,show inputLength s F+addressWidth m+w+1+1=inputLength s F+addressWidth m+w+2 from by omega] at amount
  constructor
  · omega
  · have npos:1≤ inputLength s F+addressWidth m+w+2:=by omega
    have more:=Nat.mul_le_mul_left (inputLength s F+addressWidth m+w+2) npos
    omega

theorem second_clock (n mask : Term d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (h:n.eval v=originalSize s F w) (hm:mask.eval v=2^w) : LocalScanner.totalCost (inputLength s F) (addressWidth m) w≤(localCost n mask).eval v:=by
  change _≤(clockTerm ((n.plus mask).plus (.constant 1)) LocalScanner.bill).eval v+(spare n mask).eval v
  apply (LocalScanner.bill_covers ..).trans
  rw [clock_value];simp only [Term.plus,Term.eval,Bin.eval,h,size_eq,hm,LocalScanner.box]
  exact Nat.le_add_right ..

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.second_clock
