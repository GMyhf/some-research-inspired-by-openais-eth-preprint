import Paper7.DNNFOriginalPublicGateDimensions

/-! The gate-construction template uses only the numeric extents and
window starts calculated on the original machine. A small parameter
record permits the same operands under arbitrary bounded loops. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape SourceTape.BagSource LocalScanner OrdinaryFile.Writer

structure Ports (α : Type) where
  n : α
  a : α
  w : α
  r : α
  c : α
  l : α
  k : α
  f : α
  stackBase : α
  digits : α
  bound : α
  end_ : α

def Ports.map (p : Ports α) (f : α→β) : Ports β:=⟨f p.n,f p.a,f p.w,f p.r,f p.c,f p.l,f p.k,f p.f,f p.stackBase,f p.digits,f p.bound,f p.end_⟩
def Ports.up (p : Ports (Term d)):=p.map Term.up
def Ports.values (p : Ports (Term d)) (v : Fin d→ℕ):=p.map (fun x=>x.eval v)
def ports (g : Geometry d):Ports (Term d):=⟨g.nodes,g.digits,g.width,g.masks,g.recordStart .coordinates,g.recordStart .labels,
  g.recordStart .kinds,g.recordStart .allowed,g.afterRecords,g.afterStack,g.bound,g.available⟩

theorem raised (p : Ports (Term d)) (v : Fin d→ℕ) (i : ℕ):p.up.values (extend v i)=p.values v:=by
  cases p;simp only [Ports.up,Ports.values,Ports.map,Term.lifted]

def addr (p : Ports ℕ) (i : ℕ) : RecordPin a w→ℕ
  | .coordinate (u,h)=>Cuboid.index p.c w (a+1) i u.val (BagScan.offset h)
  | .kind k=>Cuboid.index p.k 1 4 i 0 (kindIndex k).val
  | .label j=>Cuboid.index p.l 1 a i 0 j.val
  | .allowed r=>Cuboid.index p.f 1 (2^w) i 0 r.val

theorem raw_addr (g : Geometry d) (v : Fin d→ℕ) (i : ℕ) (x : RecordPin a w):
    addr ((ports g).values v) i x=recordAddress g v w a i x:=by cases x <;> rfl

def nameOp (p : Ports (Term d)) (i u h : Term d):=Cuboid.operand p.c p.w (p.a.plus (.constant 1)) i u h
def flagOp (p : Ports (Term d)) (i : Term d) (k : Kind):=Absolute.Bank.slot p.k i (kindIndex k).val
def labelOp (p : Ports (Term d)) (i j : Term d):=p.l.plus ((i.times p.a).plus j)
def allowedOp (p : Ports (Term d)) (i k : Term d):=p.f.plus ((i.times p.r).plus k)
def stackOp (p : Ports (Term d)) (i h j : Term d):=Cuboid.operand p.stackBase (Origins.Memory.levels p.n) (Origins.Memory.width p.n) i h j
def digitOp (p : Ports (Term d)) (j x : Term d):=MaskTable.operand p.digits p.bound j x

def pins (P : RecordPlan Bool a w):NicePin a P.layout.count w→Bool:=P.compile.run id
def operandValue (P : RecordPlan Bool a w) (p : NicePin a P.layout.count w):=
  (addressInfo P.layout p).elim (fun r=>(P.atIndex r.1.val).run id r.2) id

theorem compiled_pin (P : RecordPlan Bool a w) (p : NicePin a P.layout.count w):pins P p=operandValue P p:=by
  unfold pins operandValue RecordPlan.compile assemble
  cases hit:addressInfo P.layout p with
  | inr b=>cases b <;> simp [Block.project,Block.run,hit]
  | inl z=>obtain ⟨i,x⟩:=z;simp only [Block.project,Block.run,Function.comp_apply,hit,Sum.elim_inl,RecordPlan.records,Bitonic.bank_run]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.compiled_pin
