import Paper7.AlgebraPermissionTransferGridSearch
import Paper7.AlgebraPermissionTransferTableCell
import Paper7.AlgebraPermissionTransferGramOriginal

/-! Actual numerical row and packed-column selection feed the
original four transfer entries and homogeneous exponents to the
physical monomial program. -/
namespace Paper7.PermissionTransferLocatedCell
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferGridSearch PermissionTransferRankList PermissionTransferTables PermissionTransferCompute
  PermissionTransferIndices PermissionGaussianRectangle

def lift3 (x:Term u):Term (u+3):=x.up.up.up
theorem lifted (x:Term u) (p:Fin u→ℕ) (s:Axes):(lift3 x).eval (put p s)=x.eval p:=by simp only [lift3,put,Term.lifted]
theorem first_value (p:Fin u→ℕ) (s:Axes):(first_ u).eval (put p s)=s.1:=by simp [first_,put,Term.eval,extend]
theorem second_value (p:Fin u→ℕ) (s:Axes):(second_ u).eval (put p s)=s.2.1:=by simp [second_,put,Term.eval,extend]
theorem third_value (p:Fin u→ℕ) (s:Axes):(third_ u).eval (put p s)=s.2.2:=by simp [third_,put,Term.eval,extend]

def coords (h j:ℕ):Axes:=if hj:j<ncol h then natural (get ⟨j,hj⟩).val else (0,0,0)
theorem selected (h j:Term u) (body:Family (u+3)) (p:Fin u→ℕ) (hj:j.eval p<ncol (h.eval p)):
    (colT h j body).rows p=body.rows (put p (coords (h.eval p) (j.eval p))):=by
  rw [coords,dif_pos hj];exact col_value _ _ _ _ hj

def emit (h w one dst tmp row col:Term u):Family u:=rowT h row (colT (lift3 h) (lift3 col)
  (PermissionTransferTableCell.emit (lift3 (lift3 w)) (lift3 (lift3 one)) (lift3 (lift3 dst)) (lift3 (lift3 tmp)) (lift3 (lift3 h))
    (lift3 (first_ u)) (lift3 (second_ u)) (lift3 (third_ u)) (first_ (u+3)) (second_ (u+3)) (third_ (u+3))))
def emitId (h w one dst tmp col:Term u):Family u:=colT h col (PermissionTransferTableCell.emitId (lift3 w)
  (lift3 one) (lift3 dst) (lift3 tmp) (lift3 h) (first_ u) (second_ u) (third_ u))

theorem printed (h w one dst tmp row col:Term u) (p:Fin u→ℕ) (hr:row.eval p<nrow (h.eval p)) (hc:col.eval p<ncol (h.eval p)):
    (emit h w one dst tmp row col).rows p=PermissionTransferTableCell.code_ (w.eval p) (one.eval p) (dst.eval p) (tmp.eval p) (h.eval p)
      (natural (axes _ ⟨row.eval p,hr⟩)) (natural (get ⟨col.eval p,hc⟩).val):=by
  rw [emit,row_value _ _ _ _ hr,selected _ _ _ _ (by simp only [lifted];exact hc)]
  simp only [PermissionTransferTableCell.printed,lifted,first_value,second_value,third_value]
  rw [coords,dif_pos hc]

theorem printed_id (h w one dst tmp col:Term u) (p:Fin u→ℕ) (hc:col.eval p<ncol (h.eval p)):
    (emitId h w one dst tmp col).rows p=PermissionTransferTableCell.ident (w.eval p) (one.eval p) (dst.eval p) (tmp.eval p) (h.eval p)
      (natural (get ⟨col.eval p,hc⟩).val):=by
  rw [emitId,col_value _ _ _ _ hc]
  simp only [PermissionTransferTableCell.printed_id,lifted,first_value,second_value,third_value]

def axisCoords (h r:ℕ):Axes:=if hr:r<nrow h then natural (axes h ⟨r,hr⟩) else (0,0,0)
theorem printed_total (h w one dst tmp row col:Term u) (p:Fin u→ℕ) (hr:row.eval p<nrow (h.eval p)) (hc:col.eval p<ncol (h.eval p)):
    (emit h w one dst tmp row col).rows p=PermissionTransferTableCell.code_ (w.eval p) (one.eval p) (dst.eval p) (tmp.eval p) (h.eval p)
      (axisCoords (h.eval p) (row.eval p)) (coords (h.eval p) (col.eval p)):=by
  rw [axisCoords,dif_pos hr,coords,dif_pos hc];exact printed _ _ _ _ _ _ _ _ hr hc
theorem id_total (h w one dst tmp col:Term u) (p:Fin u→ℕ) (hc:col.eval p<ncol (h.eval p)):
    (emitId h w one dst tmp col).rows p=PermissionTransferTableCell.ident (w.eval p) (one.eval p) (dst.eval p) (tmp.eval p) (h.eval p)
      (coords (h.eval p) (col.eval p)):=by
  rw [coords,dif_pos hc];exact printed_id _ _ _ _ _ _ _ hc

theorem row_math {h:ℕ} (i:Fin (nrow h)) (j:Fin (ncol h)):let s:=axes h i
    PermissionTransferTableCell.result (iterate start (PermissionClausePath.letters s.1 s.2.1 s.2.2)) h (natural (get j).val)=PermissionTransferGramOriginal.row_ h i j:=by
  dsimp only
  rw [PermissionTransferGramOriginal.row_fin]
  change mono (sample (axes h i)) (get j)=_
  simp [atCell,prepare,Vector.get]
theorem target_math {h:ℕ} (j:Fin (ncol h)):PermissionTransferTableCell.result eye h (natural (get j).val)=PermissionTransferGramOriginal.target h j:=by
  rw [PermissionTransferGramOriginal.vector_fin]
  change mono eye (get j)=_
  simp [prepare,Vector.get]

#print axioms printed
#print axioms row_math
end Paper7.PermissionTransferLocatedCell
