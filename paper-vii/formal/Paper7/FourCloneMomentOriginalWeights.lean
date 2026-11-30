import Paper7.FourCloneMomentPortProduct
import Paper7.FourCloneMomentScreened

/-! Full-input zero-probe measurements on the original clone CNF.
After summing the genuine original row bits, these identities divide
nothing, even in the native word ring. Each summand in the second
identity reads its actual tile index, port and local table. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativePackets NativeTiles NativeNetwork SelectedRows ModeLabels PersistedPorts
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B d r n:ℕ}
    (F:Packing (network G regular R σ) a B) (O:Ownership F d r)
    (s:Symbols B r) (small:d<a) (φ:TruncatedProbeMenu.Base→+*R) (live:0<a) (printed:Printed O.tiles s)
theorem weighted (separate:Routing.separate F) (g:Fin r) (x:(v:OldColumns.Old F O g)→OldColumns.Port v.val→Bool):
    retainedCol F O g (OldColumns.coords F O g x)*Mode.rowProduct F O g (OldColumns.coords F O g x)=
      ∏v,OldColumns.weight F O g (Kernel.last a) (Kernel.binomial a:R) v (x v):=by
  rw [transported G regular σ F O separate];exact OldColumns.local_product F O g _ _ _
include φ live printed in
theorem zero_read (separate:Routing.separate F) (g:Fin r):
    contraction (SelectedRecurrence.childNet s small (Kernel.last a) (0:R) F O (Mode.baseline (n:=n) s) g)=
      ∏v,Columns.mass (OldColumns.weight F O g (Kernel.last a) (Kernel.binomial a:R)) v:=by
  rw [Mode.column_zero F O s small φ live printed,←(OldColumns.coords F O g).sum_comp,←Columns.baseline]
  exact Finset.sum_congr rfl (fun x _=>weighted G regular σ F O separate g x)
def atPort (k:Fin B) (g:Fin r) (u:Tile d) (j:Fin (O.tiles.cols k g u)):=colFiber F O g ⟨k,u,j⟩
include φ live printed in
theorem source_read (separate:Routing.separate F) (k:Fin B) (u:Tile d) (b:Fin n) (apart:src s k u≠dst s k u):
    let g:=src s k u
    let w:=OldColumns.weight F O g (Kernel.last a) (Kernel.binomial a:R)
    contraction (SelectedRecurrence.childNet s small (Kernel.last a) (0:R) F O (Mode.singleton s k u b) g)=
      ∑j:Fin (O.tiles.cols k g u),(O.tiles.indices k g u j:R)^b.val*
        Columns.marked w (atPort G regular σ F O k g u j).1 (fun bits=>bitR R (bits (atPort G regular σ F O k g u j).2)):=by
  dsimp only;let g:=src s k u
  rw [Mode.column_source F O s small φ live printed k u b apart,←(OldColumns.coords F O g).sum_comp]
  let w:=OldColumns.weight F O g (Kernel.last a) (Kernel.binomial a:R)
  change (∑x:(v:OldColumns.Old F O g)→OldColumns.Port v.val→Bool,(retainedCol F O g (OldColumns.coords F O g x)*Mode.rowProduct F O g (OldColumns.coords F O g x))*_)=_
  simp_rw [weighted G regular σ F O separate]
  exact Columns.moment (OldColumns.weight F O g (Kernel.last a) (Kernel.binomial a:R))
    (fun j=> (atPort G regular σ F O k g u j).1) (fun j bits=>bitR R (bits (atPort G regular σ F O k g u j).2))
    (fun j=>(O.tiles.indices k g u j:R)^b.val)
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.zero_read
#print axioms Paper7.FourCloneMoment.CNF.source_read
