import Paper7.OrdinaryMenuMarkerCertificate
import Paper7.NativeDfsPointMenu
import Paper7.AlgebraFrozenFrame

/-! Use the actual ordered list of nonzero retained centered residues, each
paired with every original symbol. The selected tape is one public tape;
modes, probe values, requested precisions and the data in the hard tensors
are absent from this computation. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativeNetwork NativePackets NativeCauchy ModeLabels NativeShadow NativeMesh
open scoped Classical BigOperators
namespace AllNodes
open NativeDfsSchedule.Point.Menu
variable {R S:Type} [CommRing R] [CommRing S] {N:Net R} {n:ℕ} {bits:Fin n→Bool} (G:Frozen S (host N bits))
abbrev number_:=(listed G.a G.u).length*64
def index:Fin (number_ G)≃Points G.a G.u×Fin 64:=finProdFinEquiv.symm.trans ((order G.a G.u).prodCongr (Equiv.refl _))
def atPoint (t:Points G.a G.u) (g:Fin 64):Query (r:=64) G.F:=
  ⟨⟨_,t.property.2.trans_le G.hu_le⟩,G.views t,t.val,g,NativeShadow.active t⟩
def query (j:Fin (number_ G)):=atPoint G ((index G) j).1 ((index G) j).2
def chosen:=agreed (query G)
theorem count:number_ G≤(2*2^G.a)*64:=by
  have h: (listed G.a G.u).length≤2^(G.a+1):=NativePhysicalSlots.count _
  have scale : 2^(G.a+1)=2*2^G.a := pow_succ' _ _
  exact Nat.mul_le_mul_right _ (h.trans_eq scale)

variable (l:(host N bits).V→SourceSeats.Word G.a 64) (c:(host N bits).W→SourceSeats.Word G.a 64)
theorem original (delta:ℕ) (cert:OrdinaryMenuCells.full (key l c) delta)
    (small:32*delta*(Fintype.card (SourceSeats.Cell G.a 64))^2≤M N n)
    (layout:∀t v,(G.views t).rg v=l v ⟨_,t.property.2.trans_le G.hu_le⟩)
    (padding:n=32*64*Fintype.card N.E) (room:1024*((2*2^G.a)*64)*64^2≤M N n)
    (t:Points G.a G.u) (g:Fin 64) {k:ℕ} (β:SelectedRows.Address (G.symbols t) (G.depth t) k)
    (z:R) (φ:TruncatedProbeMenu.Base→+*R):
    (2:R)^(M N n/(16*64))∣contraction (SelectedRecurrence.childNet (G.symbols t) (t.property.2.trans_le G.hu_le) t.val z
      (recolor G.F (literal (chosen G))) (colors G.F (G.views t) _) β g):=by
  let j:Fin (number_ G):=(index G).symm (t,g)
  have here:(query G j)=atPoint G t g:=by unfold query;rw [show (index G) j=(t,g) from (index G).apply_symm_apply _]
  have groups:∀j v,((query G) j).O.rg v=l v ((query G) j).d:=fun j v=>layout ((index G) j).1 v
  have room_:1024*(number_ G)*64^2≤M N n:=(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (count G))).trans room
  have forQuery:=simultaneous (query G) l c delta cert small groups padding room_ (by decide) j
  rw [here] at forQuery
  exact forQuery (G.symbols t) (G.printed t) β z φ
end AllNodes
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.AllNodes.original
