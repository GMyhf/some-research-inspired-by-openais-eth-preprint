import Paper7.AlgebraPermissionUniversalStrandProduct
import Paper7.AlgebraPermissionUniversalStrandSum
import Paper7.AlgebraPermissionUniversalMatrix

/-! Actual fixed-minus-one nominal scalar, with all three physical exponents derived from the occupied target and padding columns. -/
set_option maxHeartbeats 1800000
namespace Paper7.PermissionUniversalStrandChild
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativeTiles NativePackets SubdivisionSpin MeshRatio
  PermissionUniversalStrandCheck PermissionUniversalStrandLayout PermissionUniversalStrandOwners PermissionUniversalStrandRows
  PermissionUniversalVertex ZeroMode
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {E A V R:Type} [Fintype E] [Fintype A] [Fintype V] [CommRing R] {k r b:ℕ}
  (P:A×Bool≃E×Bool) (loc:E×Bool↪Segment k r b) (good:∀e,Core (cell (seat (loc e) 0)))
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
  (l:V→Word (k+2) r) (c:E→Word (k+2) r) (load:∀q,cell (seat (loc q) 0)=(l (own q),c q.1))
  (bundle:∀u,c (P (u,false)).1=c (P (u,true)).1)
local notation "L" => packing P loc good own T
local notation "O" => groups P loc good own T l c load bundle
local notation "S" => (symbols (b:=b) (r:=r) (0:Fin (k+2)))
local notation "D" => binary own T (fun _:PermissionUniversalStrand.Units (A:=A) loc=>false)
local notation "ha" => pos k
local notation "t" => prev (k+2)
variable (g:Fin r) (left:∀v,l v 0=g) (right:∀e,c e 0=g)
local notation "F" => FCol P loc good own T l c load bundle g
local notation "B" => FRow P loc good own T l c load bundle g
local notation "π" => perm P loc good own T l c load bundle g
local notation "J" => ownerSplit P loc good own T l c load bundle g right
local notation "H" => second P loc good own T l c load bundle g left

variable (φ:TruncatedProbeMenu.Base→+*R) (n:ℕ)
noncomputable abbrev value:R:=contraction (SelectedRecurrence.childNet S ha t (0:R) L O (ZeroMode.empty S 0 n) g)

include left right φ in
theorem child:value P loc good own T l c load bundle g n=
    (2:R)^(Fintype.card E)*
    ((3:R)^(Fintype.card F-Fintype.card {u:A // Live P loc u})*(5:R)^(Fintype.card {u:A // Live P loc u}))*
    PermissionUniversalSoft.soft (fun z=>PermissionUniversalLocal.weights own T (fun q=>z (P.symm q)))
      (PermissionUniversalSoft.edge (-1:R)):=by
  classical
  unfold value
  have actual:=PermissionUniversalVertex.physical (n:=n) L O D S ha t 0 (-1:R) (PermissionUniversalMatrix.previous φ (L).P) (printed 0) g
  apply actual.trans
  change (∑x:Owned L O g→Bool,∏v:Vert L O g,term P loc good own T l c load bundle g x v)=_
  simp_rw [PermissionUniversalStrandProduct.product P loc good own T l c load bundle g left right]
  let h (x:A→Bool):R:=∏v:V,PermissionUniversalWarp.port own T (-1) (fun q=>x (P.symm q).1) v
  let f (x:F→Bool):R:=(∏u:F,PermissionUniversalFiller.test (x u))*∏j:{a:A //Live P loc a},PermissionUniversalFiller.test (x (H j))
  change (∑x:Owned L O g→Bool,h (fun a=>x (J (.inr (.inl a))))*f (fun y=>x (J (.inr (.inr y)))))=_
  refine Eq.trans ?_ ((PermissionUniversalStrandSum.three J h f).trans ?_)
  · apply Finset.sum_congr _ (fun _ _=>rfl);ext;simp
  have he:(∑x,h x)=_:=PermissionUniversalWarp.assemble own T P (-1:R)
  have fe:=PermissionUniversalFiller.exact_factor (R:=R) H
  dsimp only [f];rw [he,fe];ring

#print axioms child
end Paper7.PermissionUniversalStrandChild
