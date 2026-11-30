import Paper7.FourCloneMomentDualRows
import Paper7.FourCloneMomentClearedSize

/-! The exact common odd denominator and its budget refer only to
the eligible physical target rows. The numerator stored for each
positive target row is bounded by the printed gap and precision. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open FinitePrecision NativePackets NativeTiles ModeLabels NativeCauchy
open scoped BigOperators Classical
variable {a B r:ℕ} {P:Layout a B} (L:TileMap P 0 r) (s:Symbols B r) (live:0<a) (room:1<a) (pr:Printed L s)
  (k:Fin B) (u:Tile 0) (apart:src s k u≠dst s k u)
abbrev rows_:=Fin (L.rows k (dst s k u))
def gapNat (i:rows_ L s k u):ℕ:=(rowGap L live k (dst s k u) i u).toNat
def denominator (b:ℕ):ℕ:=ClearedSize.oddDenominator (gapNat L s live k u) b
include room pr apart in
theorem gap_real (i:rows_ L s k u):
    (gapNat L s live k u i:ℤ)=rowGap L live k (dst s k u) i u ∧
      0<gapNat L s live k u i ∧ Odd (gapNat L s live k u i) ∧ gapNat L s live k u i≤2*2^a:=by
  let h:=gap_sign L s room pr k (dst s k u) i u apart
  have pos:0<rowGap L live k (dst s k u) i u:=h.1
  have eq_:(gapNat L s live k u i:ℤ)=rowGap L live k (dst s k u) i u:=Int.toNat_of_nonneg pos.le
  have positive:0<gapNat L s live k u i:=by omega
  have odd:Odd (gapNat L s live k u i):=by exact_mod_cast (show Odd (gapNat L s live k u i:ℤ) by rw [eq_];exact h.2.1)
  refine ⟨eq_,positive,odd,?_⟩
  let t:=Kernel.last a;let e:=FiniteTiles.anchor L live k (dst s k u) i u
  have anchor:=FiniteTiles.anchor_gap L live k (dst s k u) i u
  have node_:node (origin a) t=((2^a:ℕ):ℤ)-1:=PermissionUniversalRight.node_right
  have real_:= (P.rowSlot k (L.rowAt k ⟨dst s k u,i⟩)).isLt
  change node (origin a) e=_ at anchor
  have raw:rowGap L live k (dst s k u) i u=((2^a:ℕ):ℤ)-1 + (P.rowSlot k (L.rowAt k ⟨dst s k u,i⟩)).val-u.val:=by
    change gap t e=_;unfold node gap at anchor node_;unfold gap;omega
  have zle:(gapNat L s live k u i:ℤ)≤2*((2^a:ℕ):ℤ):=by rw [eq_,raw];omega
  exact_mod_cast zle
theorem row_count : Fintype.card (rows_ L s k u)≤2^a:=by
  rw [Fintype.card_fin];let idx:=fun i:rows_ L s k u=>P.rowSlot k (L.rowAt k ⟨dst s k u,i⟩)
  have inj:Function.Injective idx:=fun i j eq_=>eq_of_heq (Sigma.mk.inj ((L.rowAt k).injective (P.row_inj k eq_))).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective idx inj
include room pr apart in
theorem den_bounds (b:ℕ) (order:b+1≤2^a):Odd (denominator L s live k u b) ∧
    0<denominator L s live k u b ∧ denominator L s live k u b≤2^((2^a+1)*(2^a)^2):=by
  have odd:=ClearedSize.odd (gapNat L s live k u) b (fun i=>(gap_real L s live room pr k u apart i).2.2.1)
  have pos:0<denominator L s live k u b :=by
    unfold denominator ClearedSize.oddDenominator;exact Finset.prod_pos (fun i _=>pow_pos (gap_real L s live room pr k u apart i).2.1 _)
  refine ⟨odd,pos,ClearedSize.size _ _ _ ?_ order (fun i=>(gap_real L s live room pr k u apart i).2.2.2)⟩
  exact row_count L s k u
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.den_bounds
