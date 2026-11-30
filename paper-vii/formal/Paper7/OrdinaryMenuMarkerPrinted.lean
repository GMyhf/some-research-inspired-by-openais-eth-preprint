import Paper7.OrdinaryMenuMarkerPublic
import Paper7.OrdinaryMenuMarkerTables
import Paper7.OrdinaryMenuMarkerAllNodes
import Paper7.OrdinaryMenuMarkerPrice
import Paper7.OrdinaryMenuMarkerGrowth
/-! Compute the row-pair objective from the supplied physical layout,
fix one vector, and retain that same vector when the old local truth
tables change arbitrarily. Every relevant node is present in one list. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativeNetwork NativePackets NativeCauchy ModeLabels NativeShadow NativeMesh
open scoped Classical BigOperators
variable {R S:Type} [CommRing R] [CommRing S] {n a B r:ℕ} {N:Net R} {bits:Fin n→Bool} {F:Packing (host N bits) a B}
def publicSheet (q:Query (r:=r) F):Sheet (Fin q.size) n where
  row:=actualRow q
  left:=by intro i j e;apply q.sheet.left;change (actualRow q i).first=(actualRow q j).first at e;simpa only [fields] using e
  right:=by intro i j z h k;exact q.sheet.right (by simpa only [fields] using h) (by simpa only [fields] using k)
@[simp] theorem source_sheet (q:Query (r:=r) F):publicSheet q=q.sheet:=by
  cases h:q.sheet with | mk v _ _=>
    have eq_:actualRow q=v:=funext (fun i=>(fields q i).trans (congrFun (congrArg Sheet.row h) i))
    simp only [publicSheet,eq_]
open AllNodes
variable (G:Frozen S (host N bits))
abbrev sheets (j:Fin (number_ G)):=publicSheet (query G j)
def literalRun:=run (fun j=>(query G j).size) (sheets G)
theorem same_vector:(literalRun G).1=fun i=>some (chosen G i):=by
  have same:sheets G=(fun j=>(query G j).sheet):=funext (fun j=>source_sheet _)
  rw [literalRun,same];exact selected _ _
theorem layout_work:(literalRun G).2≤1+n*(6+4*(1+40*((number_ G)*(M N n)^2))):=by
  apply (visited _ _).trans
  have size_:∀j,(query G j).size≤M N n:=fun j=>(query G j).wire_size.trans_eq (by change Fintype.card (N.E⊕Fin n)=_;simp [M])
  have fit:(∑j:Fin (number_ G),(query G j).size*(query G j).size)≤number_ G*(M N n)^2:=by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>Nat.mul_le_mul (size_ j) (size_ j))).trans_eq;simp [pow_two]
  gcongr
variable (l:(host N bits).V→SourceSeats.Word G.a 64) (c:(host N bits).W→SourceSeats.Word G.a 64)
variable (left:(v:N.V)→({e:N.E//N.left e=v}→Bool)→R) (right:(v:N.W)→({e:N.E//N.right e=v}→Bool)→R)
theorem all_tables (delta:ℕ) (cert:OrdinaryMenuCells.full (key l c) delta)
    (small:32*delta*(Fintype.card (SourceSeats.Cell G.a 64))^2≤M N n)
    (layout:∀t v,(G.views t).rg v=l v ⟨_,t.property.2.trans_le G.hu_le⟩)
    (padding:n=32*64*Fintype.card N.E) (room:1024*((2*2^G.a)*64)*64^2≤M N n)
    (t:Points G.a G.u) (g:Fin 64) {k:ℕ} (β:SelectedRows.Address (G.symbols t) (G.depth t) k)
    (z:R) (φ:TruncatedProbeMenu.Base→+*R):
    (2:R)^(M N n/(16*64))∣contraction (SelectedRecurrence.childNet (G.symbols t) (t.property.2.trans_le G.hu_le) t.val z
      (recolor (tablePack left right G.F) (literal (chosen G))) (colors _ (tableColors left right G.F (G.views t)) _) β g):=by
  let j:Fin (number_ G):=(index G).symm (t,g)
  have here:(query G j)=atPoint G t g:=by unfold query;rw [show (index G) j=(t,g) from (index G).apply_symm_apply _]
  have groups:∀j v,((query G) j).O.rg v=l v ((query G) j).d:=fun j v=>layout ((index G) j).1 v
  have room_:1024*(number_ G)*64^2≤M N n:=(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (count G))).trans room
  have cnt:Fintype.card (host N bits).E=M N n:=by change Fintype.card (N.E⊕Fin n)=_;simp [M]
  have result:=same_tape left right G.F (query G) (M N n) (by decide) cnt (half_rows _ l c delta cert small groups padding) room_ j
  change M N n≤16*64*((tableQuery left right G.F (query G j)).bads (chosen G)).card at result
  rw [here] at result
  exact (tableQuery left right G.F (atPoint G t g)).returned (chosen G) _ ((Nat.div_le_div_right result).trans_eq
    (Nat.mul_div_cancel_left _ (by decide))) (G.symbols t) (G.printed t) β z φ
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.same_vector
#print axioms Paper7.OrdinaryMenuMarkers.layout_work
#print axioms Paper7.OrdinaryMenuMarkers.all_tables
