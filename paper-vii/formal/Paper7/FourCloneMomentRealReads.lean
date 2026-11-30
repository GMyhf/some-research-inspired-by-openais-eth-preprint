import Paper7.FourCloneMomentKnownColumns
import Paper7.FourCloneMomentNativeWord
import Paper7.FourCloneMomentPaperSize

/-! Source-child acquisition at native precision, followed by the
real word-coordinate read. These equalities apply simultaneously to
all baseline groups and to every chosen singleton, including order
zero. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open Polynomial FinitePrecision NativeNetwork NativePackets ModeLabels Locations
open scoped Classical BigOperators Polynomial
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {p a B r:ℕ} {f:(Word p)[X]} (hf:f.Monic) (hd:0<f.natDegree) (σ:V→Bool)
  (F:Packing (network G regular (NativeWord.Root f) σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (separate:Routing.separate F)
  (volume:B*2^a≤3*Fintype.card (Wire G)) (width:7*Fintype.card (Wire G)+2^a*((2^a).log2+1)<p)
def baselineFile (g:Fin r):NativeWord.Root f:=
  contraction (SelectedRecurrence.childNet s live (Kernel.last a) (0:NativeWord.Root f) F O (Mode.baseline (n:=p) s) g)
def singletonFile (k:Fin B) (u:Tile 0) (b:Fin p):NativeWord.Root f:=
  contraction (SelectedRecurrence.childNet s live (Kernel.last a) (0:NativeWord.Root f) F O (Mode.singleton s k u b) (src s k u))
include hd pr separate volume width in
theorem baseline_read (g:Fin r):NativeWord.read hf (baselineFile G regular σ F O s live g)=baseNat G regular σ F O g:=by
  have cap:=Bounds.baseline (baseline_fit G regular σ F O g) ((Nat.mul_comm ..).trans_le volume)
  unfold baselineFile
  rw [base_acquired G regular σ F O s live (NativeWord.lift f) live pr separate g]
  apply NativeWord.exact hf hd
  exact cap.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (by omega))
include hd pr separate volume width in
theorem singleton_read (k:Fin B) (u:Tile 0) (b:Fin p) (apart:src s k u≠dst s k u) (order:b.val+1≤2^a):
    NativeWord.read hf (singletonFile G regular σ F O s live k u b)=momentNat G regular σ F O s k u b.val:=by
  unfold singletonFile
  rw [moment_acquired G regular σ F O s live (NativeWord.lift f) live pr separate k u b apart]
  apply NativeWord.exact hf hd
  exact (actual_bits G regular σ F O s live volume k u b.val order).2.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) width)
include hd pr separate volume width in
theorem actual_decoder (k:Fin B) (u:Tile 0) (apart:src s k u≠dst s k u) (miss:∀v,¬Routing.last_ F (pinWire G v)):
    let t:TileKey B r:=(k,src s k u,u);let pins:=positions G regular σ F O t
    let idx:=fun j:Fin pins.card=>O.tiles.indices k t.2.1 u ((enumerate pins j).val)
    ∃order:Fin pins.card→Fin p,(∀i,(order i).val=i.val) ∧
      (∀j,∃q:NativeDfsBudget.Original.Screened s 0 p 1,NativeDfsBudget.Original.address s q.val=Mode.singleton s k u (order j)) ∧
      recover idx (fun b=>known G regular σ F O t b.val)
        (fun b=>(NativeWord.read hf (singletonFile G regular σ F O s live k u (order b)):ℤ))=
        fun j=>signAt G regular σ F O t (enumerate pins j).val:=by
  let t:TileKey B r:=(k,src s k u,u);let pins:=positions G regular σ F O t
  have cap:pins.card≤2^(a-1):=by
    apply le_trans _ (Mode.tile_size O.tiles k (src s k u) u live);simpa [pins,cells,t] using Finset.card_le_univ pins
  have side:2^(a-1)≤2^a:=Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have lo:2^a≤p:=by
    exact (Nat.le_mul_of_pos_right (2^a) (Nat.zero_lt_succ ((2^a).log2))).trans
      ((Nat.le_add_left _ _).trans width.le)
  let order:=fun j:Fin pins.card=>(⟨j.val,j.isLt.trans_le (cap.trans (side.trans lo))⟩:Fin p)
  refine ⟨order,fun _=>rfl,fun j=>(Mode.legal s k u (order j) apart 1 (by decide)).1,?_⟩
  have real_(j:Fin pins.card):NativeWord.read hf (singletonFile G regular σ F O s live k u (order j))=momentNat G regular σ F O s k u j.val:=
    singleton_read G regular hf hd σ F O s live pr separate volume width k u (order j) apart (j.isLt.trans_le (cap.trans side))
  change recover _ (fun b=>known G regular σ F O t b.val) (fun b=>(NativeWord.read hf (singletonFile G regular σ F O s live k u (order b)):ℤ))=_
  simp_rw [real_]
  have known_(b:Fin pins.card):known G regular σ F O t b.val=background G regular σ F O t b.val:=(background_known G regular σ F O t b.val miss).symm
  simp_rw [known_]
  exact recover_tile G regular σ F O s k u miss
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.actual_decoder
