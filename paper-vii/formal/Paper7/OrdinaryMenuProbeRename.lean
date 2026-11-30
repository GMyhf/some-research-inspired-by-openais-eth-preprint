import Paper7.FinitePrecisionGraphRename

/-! Physical port and tensor renaming preserves every complete numerical
probe on the original working ring, before interpolation or truncation. -/
namespace Paper7.NativeRename
open NativeNetwork NativePackets
open scoped BigOperators
variable {R:Type} [CommRing R] {N C:Net R} {a B:ℕ} (e:Iso N C) (F:Packing N a B)
theorem left_probes (y:Y F.P):leftValue (transport e F) y=leftValue F y:=by
  have bits:rowBits (transport e F) y ∘ e.edges=rowBits F y:=by
    funext w
    change (fun p:Row F.P=>y p.1 p.2) (F.rowWire.symm (e.edges.symm (e.edges w)))=_
    rw [Equiv.symm_apply_apply];rfl
  unfold leftValue
  apply ((e.rows.prod_comp (fun v=>C.lval v (rowBits (transport e F) y))).symm).trans
  apply Finset.prod_congr rfl
  intro v _
  rw [e.rowEval,bits]
theorem right_probes (x:Xbits F.P):rightValue (transport e F) x=rightValue F x:=by
  have bits:colBits (transport e F) x ∘ e.edges=colBits F x:=by
    funext w
    change (fun p:Col F.P=>x p.1 p.2) (F.colWire.symm (e.edges.symm (e.edges w)))=_
    rw [Equiv.symm_apply_apply];rfl
  unfold rightValue
  apply ((e.cols.prod_comp (fun v=>C.rval v (colBits (transport e F) x))).symm).trans
  apply Finset.prod_congr rfl
  intro v _
  rw [e.colEval,bits]
theorem complete_probes (t:FinitePrecision.Word (a+1)) (z:R):
    deformation (transport e F).P (leftValue (transport e F)) (rightValue (transport e F))
      (weights (transport e F).P t z)=deformation F.P (leftValue F) (rightValue F) (weights F.P t z):=by
  change deformation F.P _ _ (weights F.P t z)=_
  rw [funext (left_probes e F),funext (right_probes e F)]
end Paper7.NativeRename
#print axioms Paper7.NativeRename.complete_probes
