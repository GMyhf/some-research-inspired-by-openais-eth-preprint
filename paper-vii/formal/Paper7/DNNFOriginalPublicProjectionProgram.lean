import Paper7.DNNFOriginalPublicProjectionFile
import Paper7.DNNFOriginalPublicPartitionCopy
import Paper7.WordMultiTapeSelectedWindow

/-! One program takes the original contiguous binary file. It works to
the right of its real header, retains that header while marking the DAG,
reads the original partition word, and selects the serialized output. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource LocalScanner ClauseScan OrdinaryFile.Writer Paper7.CircuitLanguages.Preparation

def five : Fin 5→Term 6:=fun i=>.var i.castSucc
def avar : Term 6:=.var (Fin.last 5)
def Avar : Term 6:=.var ((1:Fin 5).castSucc)
def Wvar : Term 6:=.var ((2:Fin 5).castSucc)
def headTerm:Term 6:=((((Term.constant 3).times Avar).plus avar).plus Wvar).plus (.constant 6)
def cutTerm:Term 6:=((((Term.constant 2).times Avar).plus avar).plus Wvar).plus (.constant 4)
def p6:Ports (Term 6):=(ports originalGeometry).up
def c6:Term 6:=markEnd p6

def firstStage:=Family.Window.place rawMarked five headTerm
def copyStage:=NativeBinary.copyTemplate (Avar.plus (.constant 2)) cutTerm (headTerm.plus c6)
def lastStage:=Family.Window.place (writeSlots p6 c6 avar) Term.var headTerm
def allStages:Family 6:=.seq firstStage (.seq copyStage lastStage)
def fileSlots:FamilyFile.Selection 6:=(outputSelection p6 c6).place headTerm

def geometry6 (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ):=extend (extracted s F w) (addressWidth m)
theorem measured6 (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ):
    let v:=geometry6 (m:=m) (n:=n) s F w
    Family.Window.args five v=extracted s F w ∧ avar.eval v=addressWidth m ∧ Avar.eval v=addressWidth (m+n) ∧ Wvar.eval v=w ∧
    headTerm.eval v=headSize (addressWidth (m+n)) (addressWidth m) w ∧ cutTerm.eval v=cutStart (addressWidth (m+n)) (addressWidth m) w:=by
  have orig:Family.Window.args five (geometry6 (m:=m) (n:=n) s F w)=extracted s F w:=by
    funext i;change extend (extracted s F w) (addressWidth m) i.castSucc=_;simp [extend]
  have av:avar.eval (geometry6 (m:=m) (n:=n) s F w)=addressWidth m:=by simp only [avar,geometry6,Term.eval,extend,Fin.lastCases_last]
  have a:Avar.eval (geometry6 (m:=m) (n:=n) s F w)=addressWidth (m+n):=(congrFun orig 1).trans rfl
  have width:Wvar.eval (geometry6 (m:=m) (n:=n) s F w)=w:=(congrFun orig 2).trans rfl
  exact ⟨orig,av,a,width,by simp only [headTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,av,a,width];rfl,
    by simp only [cutTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,av,a,width];rfl⟩

set_option Elab.async false

private theorem digits_inside (geo : Geometry k) (v : Fin k→ℕ):
    geo.digits.eval v<geo.bound.eval v:=by
  simp only [Geometry.bound,Term.plus,Term.eval,Bin.eval];omega

private theorem placed_stages (a b last_ : Family d) (selected : FamilyFile.Selection d)
    (h : Term d) (v : Fin d→ℕ) (src : ℤ→Bool):
    FamilyFile.result (.seq a (.seq b (Family.Window.place last_ Term.var h))) (selected.place h) v src=
      FamilyFile.result last_ selected v (windowMem (h.eval v) (rows 0 (rows 0 src (a.rows v)) (b.rows v))):=by
  let out:=rows 0 (rows 0 src (a.rows v)) (b.rows v)
  change Guarded.fields (rows 0 src (a.rows v++(b.rows v++(Family.Window.place last_ Term.var h).rows v))) 0 _=_
  rw [Flat.rows_append,Flat.rows_append]
  exact FamilyFile.shifted_result last_ selected h v out _ (fun j=>(window_at (h.eval v) out j).symm)

attribute [local irreducible] rawMarked writeSlots

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem original_result {V W : Type} [DecidableEq V] [DecidableEq W] (e : V≃Fin m) (f : W≃Fin n)
    (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ) (mode : Bool) (good:Proper s F w):
    let P:=plan s F w
  let xs:=ProjectionHeader.put ⟨m,n,w,mode⟩ (bitsOf s F)
    let v:=geometry6 (m:=m) (n:=n) s F w
    ∃D : DAG (V⊕W) (P.layout.count*2^w*5),D.Decomp ∧ D.Deterministic ∧ (∀z,D.sem z D.root↔Holds F (z ∘ (joined e f).symm)) ∧
      FamilyFile.result allStages fileSlots v (SourceTape.input xs)=(OrdinaryFile.file ((address m).via e)).bits ⟨_,OrdinaryFile.Writer.selected mode D⟩:=by
  let xs:=ProjectionHeader.put ⟨m,n,w,mode⟩ (bitsOf s F)
  let v:=geometry6 (m:=m) (n:=n) s F w
  let src:=SourceTape.input xs
  let body:=SourceTape.input (bitsOf s F)
  let H:=headTerm.eval v
  let start:=cutTerm.eval v
  let mid:=rows 0 src (firstStage.rows v)
  let out:=rows 0 mid (copyStage.rows v)
  obtain ⟨args_,av,a,_,Hval,startval⟩:=measured6 (m:=m) (n:=n) s F w
  change H=headSize _ _ w at Hval
  change start=cutStart _ _ w at startval
  have input_:Flat.Corresponds (H+·) src body:=by intro j;rw [Hval];exact body_input m n w mode (bitsOf s F) j
  obtain ⟨window_,prior⟩:=Family.Window.run_exact rawMarked five headTerm v src body input_
  rw [args_] at window_
  obtain ⟨D,B,dec,det,truth⟩:=marked_bank e f s F w good
  have srcGeo:p6.values v=(ports originalGeometry).values (extracted s F w):=raised ..
  have M:Marked (p6.values v) (joined e f) D (rows 0 body (rawMarked.rows (extracted s F w))):=
    Eq.mpr (congrArg (fun q=>Marked q (joined e f) D (rows 0 body (rawMarked.rows (extracted s F w)))) srcGeo) B
  have small:addressWidth (m+n)<p6.bound.eval v:=by
    change addressWidth (m+n)<(ports originalGeometry).bound.up.eval (extend (extracted s F w) (addressWidth m))
    rw [Term.lifted];exact digits_inside originalGeometry (extracted s F w)
  have a6:p6.a.eval v=addressWidth (m+n):=M.arity
  have room:start+p6.a.eval v+2≤H:=by rw [Hval,startval,a6];unfold headSize cutStart;omega
  have kept : ∀j<H,mid j=src j:=prior
  have cut_j (j : ℕ) (hj:j<p6.a.eval v+1):mid (start+j:ℕ)=m.testBit j:=by
    rw [kept _ (by omega),startval];exact cut_input m n w mode (bitsOf s F) j (by rwa [←a6])
  have mode_j:mid (start+(p6.a.eval v+1):ℕ)=mode:=by rw [kept _ (by omega),startval,a6];exact mode_input m n w mode (bitsOf s F)
  have copy_ :copyStage.rows v=NativeBinary.copyRows (p6.a.eval v+2) start (H+c6.eval v):=by
    rw [copyStage,NativeBinary.copy_template];change NativeBinary.copyRows (Avar.eval v+2) _ _=_
    rw [a,a6];rfl
  have frame:=partition_copied M small H start mid window_ room (a6 ▸ (ProjectionHeader.count_fits m n).2) cut_j mode_j
  have X:Partition (p6.values v) (c6.eval v) m mode (joined e f) D (windowMem H out):=by
    dsimp only [out];rw [copy_];exact frame
  refine ⟨D,dec,det,truth,?_⟩
  exact (placed_stages firstStage copyStage (writeSlots p6 c6 avar) (outputSelection p6 c6) headTerm v src).trans (selected_file X av)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.original_result
