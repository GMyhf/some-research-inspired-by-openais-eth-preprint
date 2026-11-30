import Paper7.FinitePrecisionNativeTileMap

/-! Original printed slots determine the actual bounded numerical
addresses used by the public coefficient machine. -/
namespace Paper7.NativePublicGeometry
open FinitePrecision NativePackets NativeTiles FiniteTiles

theorem origin_value (a:ℕ):(origin a).val=2^a:=by
  unfold origin
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [pow_succ 2 a]
  have:=Nat.two_pow_pos a
  omega

theorem address_value {a B:ℕ} (G:Layout a B) {p:Fin B}
    (i:Fin (G.rows p)) (j:Fin (G.cols p)):
    (address G i j).val=2^a+(G.colSlot p j).val-(G.rowSlot p i).val:=by
  unfold address
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [pow_succ 2 a]
  have:0<2^a:=Nat.two_pow_pos a
  have: (G.colSlot p j).val<2^a:=(G.colSlot p j).isLt
  omega

theorem anchor_value {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups)
    (small:d<a) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (r:Fin (2^(d+1))):
    (anchor L small p g i r).val=2^a+r.val-(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val:=by
  unfold anchor
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [pow_succ 2 a]
  have:0<2^a:=Nat.two_pow_pos a
  have bound:r.val<2^a:=r.isLt.trans_le (Nat.pow_le_pow_right (by decide) small)
  omega

#print axioms origin_value
#print axioms address_value
#print axioms anchor_value
end Paper7.NativePublicGeometry
