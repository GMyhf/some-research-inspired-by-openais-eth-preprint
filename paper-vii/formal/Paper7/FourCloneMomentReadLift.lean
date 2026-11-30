import Paper7.FourCloneMomentNatural
import Paper7.FourCloneMomentTerms
import Mathlib.Algebra.CharP.Basic

/-! The ordinary integer local evaluator and the genuine finite-word
child agree by coefficient normalization. Native characteristic and
the explicit bit ceiling then determine its exact nonnegative integer
uniquely; the rational decoder never divides inside the finite ring. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativePackets NativeTiles NativeNetwork SelectedRows ModeLabels
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B d r n:ℕ}
    (F:Packing (network G regular R σ) a B) (O:Ownership F d r) (s:Symbols B r) (small:d<a)
    (φ:TruncatedProbeMenu.Base→+*R) (live:0<a) (printed:Printed O.tiles s)
def baseNat (g:Fin r):ℕ:=∏v,Columns.mass (natWeight G regular σ F O g) v
def momentNat (k:Fin B) (u:Tile d) (b:ℕ):ℕ:=
  let g:=src s k u;let w:=natWeight G regular σ F O g
  ∑j:Fin (O.tiles.cols k g u),(O.tiles.indices k g u j)^b*
    Columns.marked w (atPort G regular σ F O k g u j).1 (fun bits=>(bits (atPort G regular σ F O k g u j).2).toNat)
theorem base_positive (g:Fin r):0<baseNat G regular σ F O g:=
  Columns.positive _ (local_positive G regular σ F O g)
include φ live printed in
theorem base_acquired (separate:Routing.separate F) (g:Fin r):
    contraction (SelectedRecurrence.childNet s small (Kernel.last a) (0:R) F O (Mode.baseline (n:=n) s) g)=
      (baseNat G regular σ F O g:R):=by
  rw [zero_read G regular σ F O s small φ live printed separate g,baseNat,Nat.cast_prod]
  apply Finset.prod_congr rfl;intro v _;unfold Columns.mass
  rw [Nat.cast_sum];exact Finset.sum_congr rfl (fun x _=>literal_weight G regular σ F O g v x)
theorem bit_cast (b:Bool):bitR R b=(b.toNat:R):=by cases b <;>simp [bitR]
include φ live printed in
theorem moment_acquired (separate:Routing.separate F) (k:Fin B) (u:Tile d) (b:Fin n) (apart:src s k u≠dst s k u):
    contraction (SelectedRecurrence.childNet s small (Kernel.last a) (0:R) F O (Mode.singleton s k u b) (src s k u))=
      (momentNat G regular σ F O s k u b.val:R):=by
  rw [source_read G regular σ F O s small φ live printed separate k u b apart]
  unfold momentNat Columns.marked Columns.numerator Columns.mass
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,literal_weight,bit_cast]
theorem lift_read {p:ℕ} [CharP R (2^p)] {u v:ℕ} (small_u:u<2^p) (small_v:v<2^p)
    (same:(u:R)=v):u=v:=CharP.natCast_injOn_Iio R (2^p) small_u small_v same
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.base_acquired
#print axioms Paper7.FourCloneMoment.CNF.moment_acquired
