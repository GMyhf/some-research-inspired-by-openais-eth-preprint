import Paper7.FourCloneMomentActualHeight
import Paper7.FourCloneMomentPublicMultiplier
import Paper7.FourCloneMomentSameCoefficient
import Paper7.FourCloneMomentSignedWord

/-! On the original canonical high-precision CNF, reduce the actual
complete register list to 10M bits, interpolate its linear
coefficient, center the cleared integer and divide by its strictly
positive graph-only gain. The result is the original J7 moment. -/
noncomputable section
namespace Paper7.FourCloneMoment.Completed
open FinitePrecision NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels
  NativeDerivative ProbeDerivative PaperRing NativeProbes
open scoped Classical BigOperators Polynomial DualNumber
set_option maxHeartbeats 100000
attribute [local irreducible] SelectedRecurrence.childNet NativeNetwork.contraction
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r ss p n:ℕ} (H:Packing (CNF.network G reg (WordAt ss p) σ) a B) (K:Ownership H 0 r)
  (s:Symbols B r) (live:0<a) (room:1<a) (pr:Printed K.tiles s)
  (sep:Routing.separate H) (miss:∀v,¬Routing.last_ H (CNF.pinWire G v))
  (k:Fin B) (u:Tile 0) (b:Fin n) (cut:src s k u≠dst s k u)
abbrev M_:=Fintype.card (CNF.Wire G)
abbrev F:=CNF.inRing G reg σ H ℚ
abbrev O:=CNF.inChart G reg σ H K ℚ
abbrev q:=10*M_ G
abbrev β:=Mode.singleton s k u b
def file_:Fin (q G+1)→WordAt ss p:=fun j=>
  NativeDerivative.whole H K s live (Kernel.last a) (β s k u b) (TenMenu.bins ss p j.val)
def post (h:q G≤p) (U:ℕ) (values:Fin (q G+1)→WordAt ss p):ℤ:=
  let nodes:=fun j:Fin (q G+1)=>TenMenu.bins ss (q G) j.val
  let row:=NativeProbes.interpolate nodes (fun j=>NativeDerivative.lower ss h (values j))
  NativeIntegerCRT.centered (2^(q G)) (read ss (q G) ((U:WordAt ss (q G))*row.coeff 1))
variable (requested:q G≤p) (order:p≤n+1) (nodes:Separated (fun j:Fin (q G+1)=>TenMenu.bins ss (q G) j.val))
  (ord:b.val+1≤2^a) (vol:B*2^a≤3*M_ G) (wide:129024*(NativePhysicalSlots.Packing.classes a)^2≤M_ G) (nonempty_:0<M_ G)
include room pr sep cut order nodes ord vol wide nonempty_ in
theorem centered:
    post G requested (U K.tiles s live k u b.val) (file_ G reg σ H K s live k u b)=
      (cleared G reg σ (F G reg σ H) (O G reg σ H K) s live k u b.val:ℤ):=by
  let X:=F G reg σ H;let Y:=O G reg σ H K;let den:=U K.tiles s live k u b.val
  let z:ℤ:=cleared G reg σ X Y s live k u b.val
  have actual:(den:ℚ)*(dualValue G reg σ H K s live (Kernel.last a) (β s k u b) ℚ).snd=(z:ℚ):=by
    rw [Int.cast_natCast]
    exact (exact_integer G reg σ X Y s live room pr sep k u cut b).symm
  have read_:=true_register G reg σ s live (Kernel.last a) (β s k u b) H K pr (PermissionUniversalRight.active live)
    requested order nodes den z actual
  have size:z.natAbs≤2^(8*M_ G):=height G reg σ X Y s live room pr sep k u cut b.val ord vol wide
  change NativeIntegerCRT.centered (2^(q G)) (read ss (q G) ((den:WordAt ss (q G))*
    (lowSeries G reg σ s live (Kernel.last a) (β s k u b) H K requested).coeff 1))=z
  rw [read_];exact PaperRing.ten ss (M_ G) nonempty_ z size
def backgroundGain:ℕ:=let ρ:=fun _:V=>false;let X:=F G reg σ H;let Y:=O G reg σ H K
  gain G reg ρ (under G reg σ X ρ) (ProbeDerivative.ownership G reg σ X Y ρ) s live k u b.val
include room pr sep miss cut order nodes ord vol wide nonempty_ in
theorem measured (pop:0<K.tiles.cols k (src s k u) u):
    (post G requested (U K.tiles s live k u b.val) (file_ G reg σ H K s live k u b)).toNat/
      backgroundGain G reg σ H K s live k u b=CNF.momentNat G reg σ H K s k u b.val:=by
  rw [centered G reg σ H K s live room pr sep k u b cut requested order nodes ord vol wide nonempty_,Int.toNat_natCast]
  exact divide G reg σ (F G reg σ H) (O G reg σ H K) s live room pr sep miss k u cut b.val pop
end Paper7.FourCloneMoment.Completed
#print axioms Paper7.FourCloneMoment.Completed.measured
