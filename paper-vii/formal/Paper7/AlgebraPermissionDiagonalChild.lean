import Paper7.AlgebraPermissionDiagonalProduct
import Paper7.AlgebraPermissionUniversalStrandSum
import Paper7.AlgebraPermissionUniversalMatrix

/-! Contraction of the true nominal child in the group of the
reserved packets. Its padding exponent counts come from the physical
column fibers and the two actual row inspections. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionDiagonalChild
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativeTiles NativePackets SubdivisionSpin MeshRatio
  PermissionUniversalVertex ZeroMode PermissionDiagonalLayout PermissionDiagonalChecks PermissionDiagonalVertex
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {A U E V R:Type} [Fintype A] [Fintype U] [Fintype E] [Fintype V] [CommRing R] {k r b:ℕ}
  (γ:Word (k+2) r) (ids:(A⊕U)×Bool↪Copies b) (align:(A⊕U)×Bool≃E×Bool)
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
local notation "L" => packing γ ids align own T
local notation "O" => groups γ ids align own T
local notation "S" => (symbols (b:=b) (r:=r) (0:Fin (k+2)))
local notation "D" => binary own T (fun _:PermissionDiagonalSeats.Units γ ids=>false)
local notation "t" => prev (k+2)
local notation "ha" => PermissionUniversalStrandOwners.pos k
local notation "g" => γ 0
local notation "F" => FCol γ ids align own T (γ 0)
local notation "J" => PermissionDiagonalChecks.split γ ids align own T
local notation "H" => second γ ids align own T
variable (φ:TruncatedProbeMenu.Base→+*R) (n:ℕ)
noncomputable abbrev value:R:=contraction (SelectedRecurrence.childNet S ha t (0:R) L O (ZeroMode.empty S 0 n) g)

include φ in
theorem child:value γ ids align own T n=
    (2:R)^(Fintype.card E+Fintype.card U)*
    ((3:R)^(Fintype.card F-Fintype.card U)*(5:R)^(Fintype.card U))*
    (∑x:A→Bool,∏v:V,PermissionUniversalWarp.port own T (-1) (inputs align x) v):=by
  classical
  unfold value
  have actual:=PermissionUniversalVertex.physical (n:=n) L O D S ha t 0 (-1:R) (PermissionUniversalMatrix.previous φ (L).P) (printed 0) g
  apply actual.trans
  change (∑x:Owned L O g→Bool,∏v:Vert L O g,term γ ids align own T x v)=_
  simp_rw [PermissionDiagonalProduct.product γ ids align own T]
  let h (x:A→Bool):R:=∏v:V,PermissionUniversalWarp.port own T (-1) (inputs align x) v
  let f (x:F→Bool):R:=(∏z:F,PermissionUniversalFiller.test (x z))*∏u:U,PermissionUniversalFiller.test (x (H u))
  change (∑x:Owned L O g→Bool,h (fun a=>x (J (.inr (.inl a))))*f (fun z=>x (J (.inr (.inr z)))))=_
  refine Eq.trans ?_ ((PermissionUniversalStrandSum.three J h f).trans ?_)
  · apply Finset.sum_congr _ (fun _ _=>rfl);ext;simp
  have fe:=PermissionUniversalFiller.exact_factor (R:=R) H
  dsimp only [f];rw [fe,Fintype.card_sum];ring

#print axioms child
end Paper7.PermissionDiagonalChild
