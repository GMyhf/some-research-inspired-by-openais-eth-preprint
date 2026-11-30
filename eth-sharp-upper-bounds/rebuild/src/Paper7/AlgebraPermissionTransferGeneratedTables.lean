import Paper7.AlgebraPermissionTransferLocatedCell

/-! Generate the entire rectangular sample table and identity target
in ordinary row order from h and a stored unit. All genuine entries
are recomputed at the original indices. -/
namespace Paper7.PermissionTransferGeneratedTables
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferRankList PermissionTransferTables PermissionTransferCompute PermissionTransferIndices PermissionGaussianRectangle
  PermissionTransferGramOriginal

def nrowsT (h:Term u):=let n:=h.plus (.constant 1);n.times (n.times n)
theorem size_eval (h:Term u) (p:Fin u→ℕ):(nrowsT h).eval p=nrow (h.eval p):=by
  simp only [nrowsT,Term.plus,Term.times_value,Term.eval,Bin.eval,nrow]

def cell (h w one d i j:ℕ):List Row:=
  if a:i<nrow h then if b:j<ncol h then
    PermissionTransferTableCell.code_ w one (addr w d (ncol h) i j) (d+w*(nrow h*ncol h)) h
      (natural (axes h ⟨i,a⟩)) (natural (get ⟨j,b⟩).val) else [] else []
def matrix (h w one d:ℕ):List Row:=schedule (nrow h) (ncol h) (cell h w one d)
def column (h w one d j:ℕ):List Row:=if b:j<ncol h then
  PermissionTransferTableCell.ident w one (d+w*j) (d+w*ncol h) h (natural (get ⟨j,b⟩).val) else []
def vector (h w one d:ℕ):List Row:=(List.range (ncol h)).flatMap (column h w one d)

def matrixT (h w one d c:Term u):Family u:=let r:=nrowsT h;let tmp:=d.plus (w.times (r.times c))
  let i:Term (u+2):=.var (Fin.last u).castSucc;let j:Term (u+2):=.var (Fin.last (u+1))
  .each r (.each c.up (PermissionTransferLocatedCell.emit h.up.up w.up.up one.up.up
    (PermissionGaussianSchurTable.atT w.up.up d.up.up c.up.up i j) tmp.up.up i j))
def vectorT (h w one d c:Term u):Family u:=let j:Term (u+1):=.var (Fin.last u)
  .each c (PermissionTransferLocatedCell.emitId h.up w.up one.up (d.up.plus (w.up.times j)) (d.plus (w.times c)).up j)

theorem matrix_printed (h w one d c:Term u) (p:Fin u→ℕ) (count:c.eval p=ncol (h.eval p)):
    (matrixT h w one d c).rows p=matrix (h.eval p) (w.eval p) (one.eval p) (d.eval p):=by
  simp only [matrixT,Family.rows,size_eval,Term.lifted,count,matrix,schedule]
  apply List.flatMap_congr;intro i hi;apply List.flatMap_congr;intro j hj
  obtain ⟨ri,cj⟩:=And.intro (List.mem_range.mp hi) (List.mem_range.mp hj)
  rw [PermissionTransferLocatedCell.printed_total _ _ _ _ _ _ _ _ (by simpa only [Term.eval,extend,Fin.lastCases_castSucc,Fin.lastCases_last,Term.lifted] using ri)
    (by simpa only [Term.eval,extend,Fin.lastCases_last,Term.lifted] using cj)]
  simp only [PermissionGaussianSchurTable.atT,Term.plus,Term.times_value,Term.lifted,size_eval,Term.eval,Bin.eval,
    extend,Fin.lastCases_last,Fin.lastCases_castSucc,count]
  rw [PermissionTransferLocatedCell.axisCoords,dif_pos ri,PermissionTransferLocatedCell.coords,dif_pos cj,cell,dif_pos ri,dif_pos cj]

theorem vector_printed (h w one d c:Term u) (p:Fin u→ℕ) (count:c.eval p=ncol (h.eval p)):
    (vectorT h w one d c).rows p=vector (h.eval p) (w.eval p) (one.eval p) (d.eval p):=by
  simp only [vectorT,Family.rows,count,vector]
  apply List.flatMap_congr;intro j hj;have cj:=List.mem_range.mp hj
  rw [PermissionTransferLocatedCell.id_total _ _ _ _ _ _ _ (by simpa only [Term.eval,extend,Fin.lastCases_last,Term.lifted] using cj)]
  simp only [Term.plus,Term.times_value,Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last,count]
  rw [PermissionTransferLocatedCell.coords,dif_pos cj,column,dif_pos cj]

theorem table (h w one d:ℕ) (m:ℤ→Bool) (fit:one+w≤d) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (matrix h w one d)
    (∀i:ℕ,i<d → R i=m i) ∧ holds w d (nrow h) (ncol h) R (fun i j=>(row_ h i j:Word w)):=by
  apply PermissionGaussianRectangle.scan
  intro i j hi hj v keep
  have dest:=bounded hi hj w d
  have room:d≤d+w*(nrow h*ncol h):=Nat.le_add_right ..
  unfold cell;rw [dif_pos hi,dif_pos hj]
  obtain ⟨old,ok⟩:=PermissionTransferTableCell.value w one _ _ h (natural (axes h ⟨i,hi⟩)) (natural (get ⟨j,hj⟩).val)
    v (fit.trans room) dest ((below_view m v d one w keep fit).trans unit_)
  exact ⟨old,ok.trans (congrArg (fun x:ℤ=>encode w (x:Word w)) (PermissionTransferLocatedCell.row_math ⟨i,hi⟩ ⟨j,hj⟩))⟩

theorem target_vector (h w one d:ℕ) (m:ℤ→Bool) (fit:one+w≤d) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (vector h w one d)
    (∀i:ℕ,i<d → R i=m i) ∧ ∀j<ncol h,view R (d+w*j) w=encode w (target h j:Word w):=by
  apply PermissionWordOutputs.scan
  intro j hj v keep
  have dest:=PermissionJetProductCell.after w d j (ncol h) hj
  have room:d≤d+w*ncol h:=Nat.le_add_right ..
  unfold column;rw [dif_pos hj]
  obtain ⟨old,ok⟩:=PermissionTransferTableCell.id_value w one _ _ h (natural (get ⟨j,hj⟩).val)
    v (fit.trans room) dest ((below_view m v d one w keep fit).trans unit_)
  exact ⟨old,ok.trans (congrArg (fun x:ℤ=>encode w (x:Word w)) (PermissionTransferLocatedCell.target_math ⟨j,hj⟩))⟩

#print axioms matrix_printed
#print axioms table
#print axioms target_vector
end Paper7.PermissionTransferGeneratedTables
