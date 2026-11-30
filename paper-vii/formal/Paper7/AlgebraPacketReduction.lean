import Paper7.AlgebraShadowCongruence
import Paper7.FinitePrecisionSelectedRecurrence

/-! Scalar base change for all actual finite packet entries. The
two inverses that occur are shown to be of units before mapping;
no assumption on the resulting coefficient identity is needed. -/

namespace Paper7.NativeReduction

open FinitePrecision NativeCauchy NativePackets NativeTiles NativePacketSum FiniteTiles ModeLabels SelectedRows SelectedPacket
open scoped BigOperators

variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups)
  {R S:Type} [CommRing R] [CommRing S] (φ:R→+*S) (κ:TruncatedProbeMenu.Base→+*R)
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

include κ in
theorem kernel {m:ℕ} (o t q:Word m) (z:R) :
    φ (probe R o t q z)=probe S o t q (φ z) := by
  have hu : IsUnit (oddDen o:R) := by simpa only [map_intCast] using (base_odd _ (denominator_odd_part o)).map κ
  have inv := NativeCongruence.inverse_map φ _ hu
  rw [map_intCast] at inv
  simp only [probe,map_mul,map_add,map_prod,map_natCast,map_intCast,inv]

include κ in
theorem mode_map {m:ℕ} {p:ℕ} (o t q:Word m) (h:t≠q) (hp:(2:R)^p=0) (step k:ℕ) (z:R) :
    φ (mode o t q step k z)=mode o t q step k (φ z) := by
  have inv:=NativeCongruence.inverse_map φ _ (delta_unit κ t q h hp z)
  have e : φ (deltaUnit t q z)=deltaUnit t q (φ z) := by simp only [deltaUnit,map_add,map_mul,map_intCast,map_natCast]
  rw [e] at inv
  simp only [mode,NativeCauchy.ratio,map_mul,map_pow,kernel φ κ,map_natCast,inv]

include κ in
theorem localVal_map (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (X:Cols L p g→Bool) :
    φ (localVal L s t z p g i X)=localVal L s t (φ z) p g i X := by
  simp only [localVal,tileValue,weights,map_sum,apply_ite φ,map_mul,kernel φ κ,map_zero,bitR,map_one]

theorem measure_map (p:Fin B) (g:Fin groups) (r:Tile d) (k:ℕ) (X:Cols L p g→Bool) :
    φ (measurement L p g r k X)=measurement L p g r k X := by
  simp only [measurement,map_sum,map_mul,map_pow,map_natCast,bitR,apply_ite φ,map_zero,map_one]

include κ in
theorem target_map (h:Printed L s) (ht:Active d t) (hp:(2:R)^(n+1)=0)
    (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (v:Target s p g d n) :
    φ (targetCoeff L s small t z p g i v)=targetCoeff L s small t (φ z) p g i v := by
  have cross:=address_cross L s h small t ht p g i v.1.val v.1.property.1
  have ne := (stride_normalization _ _ _ cross).choose_spec.2.2
  exact mode_map φ κ _ _ _ ne hp _ _ z

include κ in
theorem row_map (h:Printed L s) (ht:Active d t) (hp:(2:R)^(n+1)=0)
    (p:Fin B) (g:Fin groups) (x:PBits L p g) :
    MvPolynomial.map φ (rowPolynomial (n:=n) L s small t z p g x)=rowPolynomial L s small t (φ z) p g x := by
  simp only [rowPolynomial,map_prod,literal,apply_ite (MvPolynomial.map φ),map_sub,map_one,affine,
    map_add,map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,localVal_map L φ κ,
    target_map L φ κ s small t z h ht hp]

include κ in
theorem entry_map (h:Printed L s) (ht:Active d t) (hp:(2:R)^(n+1)=0)
    (β:Address s d n) (p:Fin B) (g:Fin groups) (x:PBits L p g) :
    φ (entry L s small t z β p g x)=entry L s small t (φ z) β p g x := by
  rw [entry,map_mul,←MvPolynomial.coeff_map,row_map L φ κ s small t z h ht hp,entry]
  congr 1
  simp only [sourcePowers,map_prod,apply_ite φ,map_pow,map_one,measure_map]

#print axioms kernel
#print axioms mode_map
#print axioms entry_map

end Paper7.NativeReduction
