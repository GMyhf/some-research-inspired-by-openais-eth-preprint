import NativeProducerAssembly

/-! Exact CP74 geometry bank from physical endpoint-index callbacks, not a
wrapper that redefines the native geometry. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7
open NativeDfsControl.Files NativeDfsActive NativeDfsActive.History
open NativePhysicalSlots.File NativeGraphTrial
open NativeDfsLeaf
open CircuitEncoding.Code

theorem endpoint_words {I : Type} (src : I → Word) (V H x y : I → Nat)
    (hx : ∀ i,x i<V i) (hy : ∀ i,y i<H i)
    (v : Computes src (fun i=>tally (V i)))
    (h : Computes src (fun i=>tally (H i)))
    (l : Computes src (fun i=>tally (x i)))
    (r : Computes src (fun i=>tally (y i))) :
    Computes src (fun i=>field (V i).size (x i) ++ (field (H i).size (y i) ++ [false,false])) := by
  let p : I → Word := fun i=>pair (pair (tally (V i)) (tally (H i)))
    (pair (tally (x i)) (tally (y i)))
  let cp := copy p
  exact ((v.both h).both (l.both r)).then_
    (binary_endpoint_row p V H x y hx hy cp.first.first cp.first.second cp.second.first cp.second.second).computes

def printedGeometryRow (g : OriginalGraph) (i : Nat) : Word :=
  edgeRow (endpoints g.x g.y) (fun _=>false) (fun _=>false) i

theorem raw_bank_from_endpoint_callbacks {I : Type} (ctx : I → Word) (g : I → OriginalGraph)
    (n : ∀ i,0<(g i).E)
    (low : ∀ i (j : Fin (g i).E), (g i).Y j=false)
    (high : ∀ i (j : Fin (g i).E), (g i).X j=false)
    (number : Computes ctx (fun i=>tally (g i).E))
    (leftCount : Computes ctx (fun i=>tally (g i).V))
    (rightCount : Computes ctx (fun i=>tally (g i).H))
    (leftIndex : Computes (fun z : Σ i : I, Fin (g i).E=>pair (ctx z.1) (tally z.2.val))
      (fun z=>tally ((g z.1).x z.2).val))
    (rightIndex : Computes (fun z : Σ i : I, Fin (g i).E=>pair (ctx z.1) (tally z.2.val))
      (fun z=>tally ((g z.1).y z.2).val)) :
    Computes ctx (fun i=>(g i).graph.raw) := by
  let J := Σ i : I, Fin (g i).E
  let src : J → Word := fun z=>pair (ctx z.1) (tally z.2.val)
  have vt := (copy src).first.computes.then_ (leftCount.reindex (fun z : J=>z.1))
  have ht := (copy src).first.computes.then_ (rightCount.reindex (fun z : J=>z.1))
  have claim := endpoint_words src _ _ _ _
    (fun z => ((g z.1).x z.2).isLt) (fun z => ((g z.1).y z.2).isLt)
    vt ht leftIndex rightIndex
  have cb : Computes src (fun z=>printedGeometryRow (g z.1) z.2.val) := by
    apply claim.congr
    rintro ⟨z,⟨j,hj⟩⟩
    simp only [printedGeometryRow,edgeRow,edgeIndex,bitAt,dif_pos hj,endpoints,Bool.false_eq_true,if_false,if_true]
  have loop := collect_rows ctx (fun i=>(g i).E)
    (fun i=>printedGeometryRow (g i)) n cb
  apply ((copy ctx).computes.both number).then_ loop |>.congr
  intro i
  rw [show (g i).graph.raw = rawEdges (g i).x (g i).y (g i).Y (g i).X from rfl]
  have y : (g i).Y = fun _=>false := funext (low i)
  have x : (g i).X = fun _=>false := funext (high i)
  rw [y,x]
  rfl

#print axioms endpoint_words
#print axioms raw_bank_from_endpoint_callbacks
end
end SharpETH.Fixed.Producer



