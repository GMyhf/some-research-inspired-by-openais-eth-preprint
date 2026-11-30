import Paper7.AlgebraPermissionExposedRawGrid
import Paper7.AlgebraPermissionExposedOracleFrames
import Paper7.AlgebraPermissionExposedSolverAddress

/-! The original file and unnormalized oracle frame batch enter a
single fixed physical computation. Its interpolation input is built in
place before the whole original solver and unused-variable correction run. -/
set_option maxHeartbeats 2100000
namespace Paper7.PermissionExposedRawPostCore
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionTransferRank PermissionTransferTables
  PermissionTransferIndices PermissionTransferReadSource PermissionTransferPublicSchedule PermissionTransferGeneratedTables
  PermissionExposedOrderedRaw PermissionExposedOrderedReplies PermissionExposedGeometry
  PermissionExposedOracleFrames PermissionExposedOriginalCount
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Matrix Classical

def host (X M h:Term d):=let size:=(X.plus M).plus ((Term.constant 2).plus ((((Term.constant 36).times h).plus (.constant 2)).times h))
  (Term.constant (2^131072+2*PermissionUniversalLinearSize.constant)).times size
def price (X M h P H D:Term d):=let U:=host X M h
  (P.plus (((Term.constant 8).times H).times D)).plus ((((Term.constant 8).times ((Term.constant 3).times U)).times (U.plus (.constant 1))))
def capacity (X M h P H D w:Term d):=(price X M h P H D).plus w
def args (B M L X:Term d):Fin 4→Term d:=![B,M,L,X]
def preT (X L:Term d):=(X.plus (.constant 1)).plus L
def endT (a r w:Term d):=a.plus (r.times w)
def family (B M L X P H D h c:Term d):Family d:=
  let w:=PermissionExposedSolverAddress.wT h c;let r:=nrowsT h;let a:=preT X L
  let S:=capacity X M h P H D w;let params:=args B M L X
  let post:=Family.Window.place PermissionExposedPostState.family params (.constant 0)
  .seq (PermissionExposedFrameBatch.family h a S w r)
    (PermissionExposedFreshRun.run post (endT a r w) (Family.Window.term params PermissionExposedPostState.endT))
theorem price_value (X M h P H D:Term d) (v:Fin d→ℕ):(price X M h P H D).eval v=
    PermissionExposedOrderedRaw.bound (X.eval v) (M.eval v) (h.eval v) (P.eval v) (H.eval v) (D.eval v):=by
  simp only [price,host,PermissionExposedOrderedRaw.bound,height,Term.times_value,Term.plus,Term.eval,Bin.eval,Nat.add_assoc]

def preBytes {n:ℕ} (F:CNF (Fin n)):=PermissionExposedPostState.blanks n++PermissionIndexedFile.write F
noncomputable def input {n:ℕ} (F:CNF (Fin n)) (g:∀u:Sample (Fintype.card (Position F)),Geometry (query_ F u))
    (full:Sample (Fintype.card (Position F))→Bool) (j p H dt:ℕ):List Bool:=
  let h:=Fintype.card (Position F);let S:=PermissionExposedOrderedRaw.bound n F.length h p H dt+w_ h
  preBytes F++PermissionExposedRawGrid.blocks S (nrow h) (file F g full j p H dt)

theorem result_ {n:ℕ} (F:CNF (Fin n)) (three:∀c∈F,c.length≤3)
    (g:∀u:Sample (Fintype.card (Position F)),Geometry (query_ F u)) (full:Sample (Fintype.card (Position F))→Bool)
    (j:ℕ) (B M L X P H D h c:Term d) (v:Fin d→ℕ)
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(PermissionIndexedFile.write F).length) (nn:X.eval v=n)
    (hh:h.eval v=Fintype.card (Position F)) (cc:c.eval v=ncol (h.eval v)):
    let m:=memory (input F g full j (P.eval v) (H.eval v) (D.eval v))
    view (rows 0 m ((family B M L X P H D h c).rows v)) (addr F) (n+1)=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  let k:=Fintype.card (Position F);let p:=P.eval v;let ht:=H.eval v;let dt:=D.eval v
  let A:=preT X L;let w:=PermissionExposedSolverAddress.wT h c;let r:=nrowsT h;let S:=capacity X M h P H D w
  let Y:=sample F;let ys:=data_ k Y;let fs:=file F g full j p ht dt;let ks:=minusOne F p ht dt
  let pre:=preBytes F;let xs:=PermissionExposedPostState.input F Y;let source:=input F g full j p ht dt
  let params:=args B M L X;let E:=Family.Window.term params PermissionExposedPostState.endT
  let post:=Family.Window.place PermissionExposedPostState.family params (.constant 0)
  let before:=rows 0 (memory source) ((PermissionExposedFrameBatch.family h A S w r).rows v)
  have dims:Family.Window.args params v=dim F:=by
    funext i;fin_cases i
    · exact bb
    · exact mm
    · exact ll
    · exact nn
  have sv:r.eval v=nrow k:=(size_eval h v).trans (congrArg nrow hh)
  have wv:w.eval v=w_ k:=(PermissionExposedSolverAddress.width h c v cc).trans (congrArg w_ hh)
  have av:A.eval v=pre.length:=by simp only [A,preT,Term.plus,Term.eval,Bin.eval,nn,ll,pre,preBytes,PermissionExposedPostState.blanks,List.length_append,List.length_replicate]
  have price_:(price X M h P H D).eval v=PermissionExposedOrderedRaw.bound n F.length k p ht dt:=by rw [price_value,nn,mm,hh]
  have size_:S.eval v=PermissionExposedOrderedRaw.bound n F.length k p ht dt+w_ k:=by change (price X M h P H D).eval v+w.eval v=_;rw [price_,wv]
  have each_ (i:ℕ) (hi:i<r.eval v):=PermissionExposedOracleFrames.actual F g full j p ht dt i (hi.trans_eq sv)
  have compact:=PermissionExposedRawGrid.compacted h A S w r v pre fs ks ys av
    (by intro i hi;exact (each_ i hi).1.trans (size_ ▸ Nat.le_add_right ..))
    (by rw [size_,wv];omega) (fun i hi=>(each_ i hi).2.1)
    (by intro i hi;rw [hh];exact (each_ i hi).2.2)
  have wordEq:PermissionCoordinateInput.words (w.eval v) (r.eval v) (fun i=>(ys i:FinitePrecision.Word (w.eval v)))=
      PermissionTransferPublicFile.payload k Y:=by rw [sv,wv];rfl
  have rawEq:PermissionExposedRawGrid.blocks (S.eval v) (r.eval v) fs=PermissionExposedRawGrid.blocks
      (PermissionExposedOrderedRaw.bound n F.length k p ht dt+w_ k) (nrow k) fs:=by rw [size_,sv]
  dsimp only at compact
  rw [wordEq,rawEq] at compact
  have same:agree xs.length before (memory xs):=compact
  have total_:(endT A r w).eval v=xs.length:=by
    change A.eval v+(r.times w).eval v=_
    rw [av,Term.times_value,sv,wv];dsimp only [xs,PermissionExposedPostState.input,PermissionTransferPublicFile.payload]
    rw [List.length_append,PermissionCoordinateInput.bytes];rfl
  have clean:=PermissionExposedFreshRun.fresh post (endT A r w) E v before xs total_ same
  have located:=Family.Window.run_exact PermissionExposedPostState.family params (.constant 0) v (memory xs) (memory xs)
    (fun i=>by change memory xs (0+i:ℕ)=memory xs i;rw [Nat.zero_add])
  have upper:E.eval v=addr F+(n+1):=by
    rw [Family.Window.term_value,dims]
    simp only [PermissionExposedPostState.endT,PermissionExposedPostState.answerT,Term.plus,Term.eval,Bin.eval,Term.times_value]
    rfl
  have true_:=PermissionExposedPostState.value F three Y (PermissionExposedGridIdentity.bounded F)
    (PermissionExposedGridIdentity.bind F _ (PermissionExposedOriginalBudget.same_count F).symm Y (fun _=>rfl))
  apply Eq.trans _ true_
  dsimp only;simp only [family,Family.rows,rows_append,view_ofFn]
  apply congrArg List.ofFn;funext i
  have keep:=clean (addr F+i.val) (by rw [upper];omega)
  have step_:=located.1 (addr F+i.val)
  simp only [Term.eval,Nat.zero_add,dims] at step_
  exact keep.trans step_

#print axioms price_value
#print axioms result_
end Paper7.PermissionExposedRawPostCore
