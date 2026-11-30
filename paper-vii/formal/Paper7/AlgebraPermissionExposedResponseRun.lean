import Paper7.AlgebraPermissionExposedResponseBatch
import Paper7.AlgebraPermissionExposedCallReturn
import Paper7.AlgebraPermissionExposedResponseAnswer

/-! From a genuine original CNF and its unpadded raw word replies,
compute every row boundary, form the interpolation input, execute the
exact signed solver, and return the original answer at address zero. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Paper7.PermissionExposedResponseRun
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedNamedIncidence PermissionExposedGeometry
  PermissionExposedResponseSource PermissionExposedResponseAtlas PermissionExposedResponseBatch
  PermissionTransferRank PermissionTransferTables PermissionTransferGeneratedTables PermissionTransferPublicSchedule
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages
open scoped Classical

def args7:Fin 7→Term 9:=fun i=>(Term.var i).up.up
def h:Term 9:=PermissionExposedRawPostFile.edge.up
def c:Term 9:=PermissionExposedRawPostFile.columns
def pre:Term 9:=PermissionExposedRawPostCore.preT (args7 3) (args7 2)
def S_:Term 9:=PermissionExposedRawPostCore.capacity (args7 3) (args7 1) h (args7 4) (args7 5) (args7 6)
  (PermissionExposedSolverAddress.wT h c)
def r:Term 9:=nrowsT h
def tokens_:Term 9:=nT r S_
def base:Term 9:=top (bT pre tokens_) tokens_
def fileLen:Term 9:=sizeT pre tokens_
def body:Family 9:=.seq (PermissionExposedResponseBatch.program pre r S_)
  (PermissionExposedCallReturn.program PermissionExposedEarlyMachine.program args7 PermissionExposedEarlyMachine.dest PermissionExposedNamedCount.width_ fileLen base)
def program:Family 7:=PermissionExposedOccurrenceCounter.select_ PermissionExposedRawPostFile.B PermissionExposedRawPostFile.M PermissionExposedRawPostFile.L
  (colsT PermissionExposedRawPostFile.edge body)

theorem dims (v:Fin 7→ℕ) (edge col:ℕ):Family.Window.args args7 (extend (extend v edge) col)=v:=by
  funext i;simp only [Family.Window.args,args7,Term.lifted,Term.eval]
variable {n:ℕ} (F:CNF (Fin n))
local notation "o" => Fintype.card (Position F)
theorem computed (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀d∈F,d.length≤3)
    (geo:∀u:Sample o,Geometry (core F u)) (full:Sample o→Bool) (j p P dt:ℕ):
    let v:=PermissionExposedRawPostFile.dim F p P dt
    view (rows 0 (memory (data F geo full j p P dt)) (program.rows v)) 0 (n+1)=
      BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  let v:=PermissionExposedRawPostFile.dim F p P dt;let z:=extend v o;let u:=extend z (ncol o)
  let orig:=PermissionExposedRawPostCore.preBytes F;let xs:=answers F geo full j p P dt
  let input:=memory (data F geo full j p P dt);let file_:=PermissionExposedResponseAnswer.payload F geo full j p P dt
  let output:=rows 0 input ((PermissionExposedResponseBatch.program pre r S_).rows u)
  have select:=PermissionExposedOccurrenceCounter.picked F PermissionExposedRawPostFile.B PermissionExposedRawPostFile.M
    PermissionExposedRawPostFile.L (colsT PermissionExposedRawPostFile.edge body) v rfl rfl rfl
  have ev:PermissionExposedRawPostFile.edge.eval z=o:=PermissionExposedReplySlice.index_eval v o
  have selected:program.rows v=body.rows u:=by
    rw [program,select,cols];change body.rows (extend z (ncol (PermissionExposedRawPostFile.edge.eval z)))=_;rw [ev]
  have hv:h.eval u=o:=(Term.lifted ..).trans ev
  have cv:c.eval u=ncol o:=PermissionExposedReplySlice.index_eval z (ncol o)
  have params:Family.Window.args args7 u=v:=dims ..
  have parameters (i:Fin 7):(args7 i).eval u=v i:=congrFun params i
  have av:pre.eval u=orig.length:=by
    change (args7 3).eval u+1+(args7 2).eval u=_
    rw [parameters,parameters];simp only [orig,PermissionExposedRawPostCore.preBytes,PermissionExposedPostState.blanks,List.length_append,List.length_replicate];rfl
  have av':pre.eval u=n+1+(write F).length:=by change (args7 3).eval u+1+(args7 2).eval u=_;rw [parameters,parameters];rfl
  have rv:r.eval u=nrow o:=(size_eval ..).trans (congrArg nrow hv)
  have w: (PermissionExposedSolverAddress.wT h c).eval u=w_ o:=
    (PermissionExposedSolverAddress.width h c u (by rw [cv,hv])).trans (congrArg w_ hv)
  have sv:S_.eval u=S F p P dt:=by
    change (PermissionExposedRawPostCore.price _ _ _ _ _ _).eval u+(PermissionExposedSolverAddress.wT h c).eval u=_
    rw [PermissionExposedRawPostCore.price_value,hv,w,parameters,parameters,parameters,parameters,parameters];rfl
  have nv:tokens_.eval u=r.eval u*(S_.eval u+1):=Term.times_value ..
  have raw:Raw (pre.eval u) (tokens_.eval u) (PermissionExposedResponseTokens.tokens xs (r.eval u)) input:=by
    rw [rv,av];exact actual F geo full j p P dt _
  have fits:∀i<r.eval u,(xs i).length≤S_.eval u:=by
    intro i hi;rw [sv];exact capacity F geo full j p P dt i (rv ▸ hi)
  have stored:=PermissionExposedResponseBatch.packed pre r S_ u orig xs input av (original F geo full j p P dt) raw fits
  have fullFile:view output (base.eval u) file_.length=file_:=by
    dsimp only at stored;rw [sv,rv] at stored;exact stored
  have length_:fileLen.eval u=file_.length:=by
    change pre.eval u+((Term.constant 2).times tokens_).eval u=(orig++PermissionExposedRawGrid.blocks (S F p P dt) (nrow o) xs).length
    rw [Term.times_value,nv,av,sv,rv,List.length_append,PermissionExposedRawGrid.length_];change _+2*(_*(_+1))=_;ring
  have height_:pre.eval u≤base.eval u:=by
    rw [base,top_at];change pre.eval u≤((pre.eval u+((Term.constant 2).times tokens_).eval u+(_)+1)+(_))+_;omega
  have width_:PermissionExposedNamedCount.width_.eval (Family.Window.args args7 u)=n+1:=by rw [params];rfl
  have run:=PermissionExposedCallReturn.computed PermissionExposedEarlyMachine.program args7 PermissionExposedEarlyMachine.dest
    PermissionExposedNamedCount.width_ fileLen base u output file_ length_ fullFile
    (by rw [width_];exact (show n+1≤pre.eval u from av' ▸ Nat.le_add_right ..).trans (height_.trans (Nat.le_add_right ..)))
  dsimp only at run;rw [width_,params] at run
  dsimp only;rw [selected,body,Family.rows,rows_append];apply run.trans
  exact PermissionExposedResponseAnswer.value F small three geo full j p P dt
#print axioms computed
end Paper7.PermissionExposedResponseRun
