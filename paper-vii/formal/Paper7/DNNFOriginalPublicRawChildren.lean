import Paper7.DNNFOriginalPublicRecordBounds
import Paper7.DNNFOriginalPublicChildGrid

/-! The absolute child stack and all normalized record fields coexist
on one terminal tape of the original-file machine. One-hot stack levels
give the two immediate predecessor-root addresses in their source order. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape SourceTape.BagSource LocalScanner OrdinaryFile.Writer
set_option maxRecDepth 8192

def FieldsAt (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (mem : ℤ→Bool):=
  ∀i<(plan s F w).layout.count,∀p : RecordPin (addressWidth m) w,
    mem (recordAddress g v w (addressWidth m) i p)=((plan s F w).atIndex i).run id p

def Geometry.stack (g : Geometry d):=Absolute.Bank.program (g.recordStart .kinds) g.afterRecords g.nodes
def rawChildren : Family 5:=.seq rawRecords originalGeometry.stack
def letters (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=Absolute.read (encoded (plan s F w).layout)

theorem source_flags {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ) (geo:Exact g v s F w)
    (good:Proper s F w) (mem : ℤ→Bool) (fields:FieldsAt g v s F w mem):
    Absolute.Bank.Source mem ((g.recordStart .kinds).eval v) (g.afterRecords.eval v) (g.nodes.eval v) (letters s F w):=by
  have use_ (k : Kind) (i : ℕ) (hi:i<g.nodes.eval v):mem ((g.recordStart .kinds).eval v+i*4+(kindIndex k).val:ℕ)=actualFlag s w i k:=by
    rw [nodes_value g v geo] at hi
    have h:mem (recordAddress g v w (addressWidth m) i (.kind k))=actualFlag s w i k:=(fields i hi _).trans
      (congrFun (source_row s F w i good hi).2 (.kind k)).symm
    simpa only [recordAddress,pinPlane,pinLevel,pinColumn,Cuboid.index,height,widthOf,Nat.one_mul,Nat.zero_mul,Nat.add_zero] using h
  refine ⟨kind_space g v geo,?_,?_⟩
  · intro i hi
    have eq:=use_ .leaf i hi
    change mem ((g.recordStart .kinds).eval v+i*4+0:ℕ)=_ at eq
    rw [Nat.add_zero] at eq
    rw [nodes_value g v geo] at hi
    exact eq.trans (source_arity s F w i hi).1
  · intro i hi
    have eq:=use_ .join i hi
    rw [nodes_value g v geo] at hi
    exact eq.trans (source_arity s F w i hi).2

structure ChildData (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (mem : ℤ→Bool):Prop where
  records : FieldsAt g v s F w mem
  stack : ∀t≤g.nodes.eval v,∀h<g.nodes.eval v+2,∀j<g.nodes.eval v+1,
    mem (Origins.Memory.addr (g.afterRecords.eval v) (g.nodes.eval v) t h j)=Absolute.lane (letters s F w) t h j

theorem complete_children (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good:Proper s F w):
    let v:=extracted s F w
    ChildData originalGeometry v s F w (rows 0 (SourceTape.input (bitsOf s F)) (rawChildren.rows v)):=by
  let g:=originalGeometry
  let v:=extracted s F w
  let src:=SourceTape.input (bitsOf s F)
  let m:=rows 0 src (rawRecords.rows v)
  have geo:=original_geometry s F w
  have fields:FieldsAt g v s F w m:=raw_record_fields s F w good
  have input:=source_flags g v geo good m fields
  obtain ⟨kept,table⟩:=Absolute.Bank.stored (g.recordStart .kinds) g.afterRecords g.nodes v m (letters s F w) input
  change ChildData g v s F w (rows 0 src (rawRecords.rows v++g.stack.rows v))
  rw [Flat.rows_append]
  exact ⟨fun i hi p=>(kept _ (inside_record g v geo i hi p)).trans (fields i hi p),table⟩

theorem original_children : ∃C e : ℕ,∀{m : ℕ}(s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ),Proper s F w→
    let xs:=PrefixFile.envelope s F w
    ∃t,t≤C*(originalSize s F w+2^w+1)^e ∧ rawStopped rawChildren xs t ∧
      ChildData originalGeometry (extracted s F w) s F w (rawOut rawChildren xs t):=by
  obtain ⟨C,e,all_⟩:=raw_execute rawChildren
  refine ⟨C,e,?_⟩;intro m s F w good
  obtain ⟨t,time,stop,correct⟩:=all_ s F w
  exact ⟨t,time,stop,correct ▸ complete_children s F w good⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.original_children
