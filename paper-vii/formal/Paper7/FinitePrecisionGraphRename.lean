import Paper7.FinitePrecisionExposedReturns

/-! A renumbering of the *same* graph transports the whole packing,
every group owner, and every selected numerical child contraction. -/

namespace Paper7.NativeRename

open NativeNetwork NativePackets NativeTiles ModeLabels SelectedRows Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R:Type} [CommRing R] {N C:Net R} {a B d r n:ℕ}

structure Iso (N C:Net R) where
  edges:N.E≃C.E
  rows:N.V≃C.V
  cols:N.W≃C.W
  left:∀e,C.left (edges e)=rows (N.left e)
  right:∀e,C.right (edges e)=cols (N.right e)
  rowEval:∀v x,C.lval (rows v) x=N.lval v (x ∘ edges)
  colEval:∀v x,C.rval (cols v) x=N.rval v (x ∘ edges)

variable (e:Iso N C) (F:Packing N a B)

def transport : Packing C a B where
  P:=F.P
  M:=F.M
  rowWire:=F.rowWire.trans e.edges
  colWire:=F.colWire.trans e.edges
  aligns p i:=congrArg e.edges (F.aligns p i)

variable (O:Ownership F d r)

def owners : Ownership (transport e F) d r where
  tiles:=O.tiles
  rg w:=O.rg (e.rows.symm w)
  cg w:=O.cg (e.cols.symm w)
  row_in p g i:=by change O.rg (e.rows.symm (C.left (e.edges _)))=_;rw [e.left,Equiv.symm_apply_apply];exact O.row_in .. 
  col_in p g t j:=by change O.cg (e.cols.symm (C.right (e.edges _)))=_;rw [e.right,Equiv.symm_apply_apply];exact O.col_in ..

def fiber {U V K:Type} (f:U≃V) (l:U→K) (v:K) : {u:U // l u=v}≃{w:V // l (f.symm w)=v} :=
  Equiv.subtypeEquiv f (fun u=>by rw [Equiv.symm_apply_apply])

omit [CommRing R] in
theorem row_bits (g:Fin r) (x:RowBits O.tiles g) :
    (rowEmbed (transport e F) (owners e F O) g x) ∘ e.edges=rowEmbed F O g x := by
  funext w
  change (fun v:Row F.P=>joinR O.tiles _ v.1 v.2) (F.rowWire.symm (e.edges.symm (e.edges w)))=_
  rw [Equiv.symm_apply_apply];rfl

omit [CommRing R] in
theorem col_bits (g:Fin r) (x:ColBits O.tiles g) :
    (colEmbed (transport e F) (owners e F O) g x) ∘ e.edges=colEmbed F O g x := by
  funext w
  change (fun v:Col F.P=>joinC O.tiles _ v.1 v.2) (F.colWire.symm (e.edges.symm (e.edges w)))=_
  rw [Equiv.symm_apply_apply];rfl

theorem row_factor (g:Fin r) (x:RowBits O.tiles g) :
    retainedRow (transport e F) (owners e F O) g x=retainedRow F O g x := by
  unfold retainedRow
  let f : {v:N.V // O.rg v=g} ≃ {u:C.V // (owners e F O).rg u=g}:=fiber e.rows O.rg g
  apply ((f.prod_comp (fun v=>C.lval v.val (rowEmbed (transport e F) (owners e F O) g x))).symm).trans
  apply prod_congr rfl;intro v _
  change C.lval (e.rows v.val) _=_
  rw [e.rowEval,row_bits]

theorem col_factor (g:Fin r) (x:ColBits O.tiles g) :
    retainedCol (transport e F) (owners e F O) g x=retainedCol F O g x := by
  unfold retainedCol
  let f : {v:N.W // O.cg v=g} ≃ {u:C.W // (owners e F O).cg u=g}:=fiber e.cols O.cg g
  apply ((f.prod_comp (fun v=>C.rval v.val (colEmbed (transport e F) (owners e F O) g x))).symm).trans
  apply prod_congr rfl;intro v _
  change C.rval (e.cols v.val) _=_
  rw [e.colEval,col_bits]

theorem returns (s:Symbols B r) (small:d<a) (t:FinitePrecision.Word (a+1)) (z:R) (β:Address s d n) (g:Fin r) :
    contraction (SelectedRecurrence.childNet s small t z (transport e F) (owners e F O) β g)=
      contraction (SelectedRecurrence.childNet s small t z F O β g) := by
  rw [SelectedRecurrence.child_value,SelectedRecurrence.child_value]
  unfold SelectedPacket.value
  apply sum_congr rfl;intro w _
  change (retainedRow (transport e F) (owners e F O) g w.1*retainedCol (transport e F) (owners e F O) g w.2)*_=_
  rw [row_factor,col_factor];rfl

#print axioms row_factor
#print axioms returns

end Paper7.NativeRename
