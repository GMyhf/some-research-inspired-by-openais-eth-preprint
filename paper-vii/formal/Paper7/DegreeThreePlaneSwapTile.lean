import Paper7.DegreeThreePlaneSwapIndices

/-! All actual real segments of the adjacent wire-exchange tile. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem locations:Function.Injective point:=by decide
private theorem distinct:∀e,segments.src e≠segments.dst e:=by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem clear:∀e v,boxed (point (segments.src e)) (point (segments.dst e)) (point v)→atEdge segments e v:=by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private theorem pairs:∀e f,e≠f→simpleGuard segments point e f:=by decide
def placement:Drawing graph:=raster graph bends segments point ⟨position,p_inj⟩ ⟨number,e_inj⟩ (fun i=>(ends i).1)
  (fun i=>(ends i).2) locations distinct clear pairs
theorem planar:Planar graph:=⟨placement⟩

def boundary (v:Fin 80):Bool:=decide (v.val<16)
private theorem measured:∀v:Fin 80,
    0≤(point v).1 ∧ (point v).1≤900 ∧ 20≤(point v).2 ∧ (point v).2≤480 ∧
      ((point v).1=0 ∨ (point v).1=900 ↔ boundary v=true):=by decide
theorem boundaries (v:Fin 80):((point v).1=0 ∨ (point v).1=900)↔v.val<16:=by simpa only [boundary,decide_eq_true_eq] using (measured v).2.2.2.2
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile.planar
