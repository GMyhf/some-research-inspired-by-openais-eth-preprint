import Paper7.FourCloneMomentTargetSlope
import Paper7.FourCloneMomentCrossing

/-! Any occupied source tile has a real target row in its own packet:
invert the actual matching on an old column, retain its equal seat
and read the opposite printed symbol of that very seat. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open NativeNetwork NativePackets NativeTiles ModeLabels
variable {R:Type} [CommRing R] {N:Net R} {a B r d:ℕ} (F:Packing N a B) (O:Ownership F d r)
  (s:Symbols B r) (pr:Printed O.tiles s)
include pr in
omit [CommRing R] in
theorem target_exists (k:Fin B) (g:Fin r) (u:Tile d) (j:Fin (O.tiles.cols k g u)):
    Nonempty (Fin (O.tiles.rows k (dst s k u))):=by
  let y:=O.tiles.colAt k ⟨g,u,j⟩
  let m:=(F.M.mate k).symm y
  obtain ⟨⟨h,i⟩,hi⟩:=(O.tiles.rowAt k).surjective m
  have where_:(F.P.rowSlot k (O.tiles.rowAt k ⟨h,i⟩)).val=(F.P.colSlot k y).val:=by
    rw [hi,←F.M.identifies k m];exact congrArg (fun z=>(F.P.colSlot k z).val) ((F.M.mate k).apply_symm_apply y)
  have loc:(F.P.colSlot k y).val=u.val+2^(d+1)*O.tiles.indices k g u j:=O.tiles.physical ..
  have digit_:(digit d (F.P.rowSlot k (O.tiles.rowAt k ⟨h,i⟩)).val)=digit d u.val:=by
    rw [where_,loc];simp only [digit,Nat.add_mul_mod_self_left]
  have group_:h=dst s k u:=(pr.row k h i).trans (congrArg (fun t=>s k (!t)) digit_)
  exact ⟨Fin.cast (congrArg (O.tiles.rows k) group_) i⟩
include pr in
omit [CommRing R] in
theorem genuine (k:Fin B) (u:Tile d) (source:0<O.tiles.cols k (src s k u) u):
    0<O.tiles.rows k (dst s k u):=by
  obtain ⟨i⟩:=target_exists F O s pr k (src s k u) u ⟨0,source⟩
  exact Nat.zero_lt_of_lt i.isLt
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.target_exists
