import Paper7.FinitePrecisionNativeModes
import Paper7.AlgebraPacketTiles

/-! The modular mode coefficients on the printed addresses of the same
sparse tile map used by the exact characteristic-zero simulation. -/

namespace Paper7.FiniteTiles

open FinitePrecision NativeCauchy NativePackets NativeTiles TruncatedProbeMenu
open scoped BigOperators

variable {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups) {R:Type} [CommRing R]

def anchor (_small:d<a) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (r:Fin (2^(d+1))) : Word (a+1) :=
  ((2^a+r.val-(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val:ℕ):Word (a+1))

theorem anchor_gap (small:d<a) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (r:Fin (2^(d+1))) :
    node (origin a) (anchor L small p g i r)=(r.val:ℤ)-(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val := by
  have hc : r.val<2^a := r.isLt.trans_le (Nat.pow_le_pow_right (by decide) small)
  have hr := (G.rowSlot p (L.rowAt p ⟨g,i⟩)).isLt
  have hp:0<2^a:=by positivity
  simp only [node,gap,anchor,origin,ZMod.val_natCast,pow_succ]
  rw [Nat.mod_eq_of_lt (show 2^a+r.val-(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val<2^a*2 by omega),
    Nat.mod_eq_of_lt (show 2^a<2^a*2 by omega)]
  omega

theorem real_offset (small:d<a) (t:Word (a+1)) (p:Fin B) (g h:Fin groups)
    (i:Fin (L.rows p g)) (r:Fin (2^(d+1))) (j:Fin (L.cols p h r)) :
    gap t (address G (L.rowAt p ⟨g,i⟩) (L.colAt p ⟨h,r,j⟩))=
      gap t (anchor L small p g i r)-((2^(d+1):ℕ):ℤ)*L.indices p h r j := by
  have e:=address_gap G (L.rowAt p ⟨g,i⟩) (L.colAt p ⟨h,r,j⟩)
  rw [L.physical] at e
  have h0:=anchor_gap L small p g i r
  unfold node gap at e h0
  unfold gap
  push_cast at e ⊢
  omega

noncomputable def coefAt (small:d<a) (t:Word (a+1)) (z:R) (p:Fin B) (g:Fin groups)
    (i:Fin (L.rows p g)) (r:Fin (2^(d+1))) (k:ℕ) : R :=
  let a0:=anchor L small p g i r
  mode (origin a) t a0 (2^(d+1)/content t a0) k z

theorem real_expansion (φ:Base→+*R) (n:ℕ) (hp:(2:R)^(n+1)=0) (small:d<a)
    (t:Word (a+1)) (z:R) (p:Fin B) (g h:Fin groups) (i:Fin (L.rows p g)) (r:Fin (2^(d+1)))
    (j:Fin (L.cols p h r)) (cross:¬(2:ℤ)^(d+1)∣gap t (anchor L small p g i r)) :
    weights G t z p (L.rowAt p ⟨g,i⟩) (L.colAt p ⟨h,r,j⟩)=
      ∑k:Fin n,coefAt L small t z p g i r k*(L.indices p h r j:R)^k.val := by
  let a0:=anchor L small p g i r
  obtain ⟨s,hs,he,hn⟩:=stride_normalization t a0 d cross
  have hv : 2^(d+1)/content t a0=s := by rw [←he,Nat.mul_div_cancel_left _ (content_pos ..)]
  have hex:=real_offset L small t p g h i r j
  have hh:=congrArg (fun v:ℕ=>(v:ℤ)) he
  push_cast at hh hex
  rw [←hh] at hex
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>coefAt L small t z p g i r k*(L.indices p h r j:R)^k)]
  change probe R (origin a) t _ z=∑k∈Finset.range n,
    mode (origin a) t a0 (2^(d+1)/content t a0) k z*(L.indices p h r j:R)^k
  rw [hv]
  exact tile_expansion φ n hp (origin a) t _ _ s _ hn hs hex z

theorem real_weight (small:d<a) (t:Word (a+1)) (z:R) (p:Fin B) (g:Fin groups)
    (i:Fin (L.rows p g)) (r:Fin (2^(d+1))) (k:ℕ)
    (cross:¬(2:ℤ)^(d+1)∣gap t (anchor L small p g i r)) :
    (2:R)^(k+1)∣coefAt L small t z p g i r k := by
  let a0:=anchor L small p g i r
  obtain ⟨s,hs,he,hn⟩:=stride_normalization t a0 d cross
  have hv : 2^(d+1)/content t a0=s := by rw [←he,Nat.mul_div_cancel_left _ (content_pos ..)]
  change (2:R)^(k+1)∣mode (origin a) t a0 (2^(d+1)/content t a0) k z
  rw [hv]
  exact mode_weight _ _ _ _ _ hn hs _

#print axioms anchor_gap
#print axioms real_offset
#print axioms real_expansion
#print axioms real_weight

end Paper7.FiniteTiles
