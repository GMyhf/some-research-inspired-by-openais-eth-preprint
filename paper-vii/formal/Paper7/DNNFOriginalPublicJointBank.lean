import Paper7.DNNFOriginalPublicPairedTableau
import Paper7.DNNFOriginalPublicNormalizedHardware

/-! The normalized operands are written after the two actual terminal
arrays. Every original local clause cell, every sorted original field
and the compact original file survive this third stage. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape.BagSource NativeBinary Origins

set_option maxRecDepth 8192

structure Geometry (d : ℕ) where
  size : Term d
  start : Term d
  digits : Term d
  width : Term d
  masks : Term d
  events : Term d
  bags : Term d

def Geometry.pre (g : Geometry d):=tail_ g.size g.start g.masks
def Geometry.localAt (g : Geometry d):=tableBase g.size g.start g.masks
def Geometry.output (g : Geometry d):=Operand.nextSpace g.pre g.events g.width
def Geometry.program (g : Geometry d):=Family.seq (originalProgram g.size g.start g.masks)
  (Operand.fullProgram (eventBase g.size g.start) g.pre g.events g.width)

structure Exact (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) : Prop where
  size : g.size.eval v=originalSize s F w
  room : 8*g.size.eval v≤g.start.eval v
  digits : g.digits.eval v=BitStream.addressWidth m
  width : g.width.eval v=w
  masks : g.masks.eval v=2^w
  events : g.events.eval v=(postorder s).length
  bags : g.bags.eval v=(paths s).length

structure Complete (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (old out : ℤ→Bool) : Prop where
  preserved : agree (g.start.eval v) out old
  localCell : ∀z≤(localCost g.size g.masks).eval v,out (((g.localAt).eval v+z:ℕ):ℤ)=LocalTables.complete s F w z
  descriptor : ∀i<Operand.rowCount (postorder s).length w,∀h<7,∀j<Operand.rowWidth (postorder s).length w,
    out (Operand.address (g.pre.eval v) (postorder s).length w i h j)=Operand.read (Operand.channel h) j ((generate w (postorder s))[i]?)

theorem joint (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (geometry : Exact g v s F w)
    (old : ℤ→Bool) (raw : agree (8*g.size.eval v) old (memory (bytes (PrefixFile.envelope s F w)))) :
    Complete g v s F w old (rows 0 old (g.program.rows v)):=by
  let former:=rows 0 old ((originalProgram g.size g.start g.masks).rows v)
  obtain ⟨prefix_,events,locals⟩:=original_pair g.size g.start g.masks v s F w old geometry.size geometry.masks raw geometry.room
  have before:(eventBase g.size g.start).eval v+g.events.eval v≤g.pre.eval v:=by
    rw [geometry.events];exact event_room g.size g.start g.masks v s F w geometry.size
  obtain ⟨kept,fields⟩:=Operand.full_data (eventBase g.size g.start) g.pre g.events g.width v former s geometry.events before
    (fun i hi=>events i (hi.trans_eq geometry.events))
  have end_:=localReader.advances (middle g.size g.start) (localCost g.size g.masks) v
  have begin_:=structureReader.advances g.start (widthCost g.size) v
  have dataSize:g.start.eval v≤g.pre.eval v:=by
    change g.start.eval v≤(middle g.size g.start).eval v at begin_
    change (middle g.size g.start).eval v≤g.pre.eval v at end_
    exact begin_.trans end_
  simp only [Geometry.program,Family.rows,Flat.rows_append]
  constructor
  · intro i hi;exact (kept i (hi.trans_le dataSize)).trans (prefix_ i hi)
  · intro z hz
    have bound:(g.localAt.eval v+z)<g.pre.eval v:=localReader.contained (middle g.size g.start) (localCost g.size g.masks)
      v LocalScanner.memoryTape (0:Fin 8) z hz
    exact (kept _ bound).trans (locals z hz)
  · intro i hi h hh j hj
    rw [←geometry.width] at hi hj ⊢
    exact fields i hi h hh j hj

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.joint
