import Paper7.FinitePrecisionMenuRows
import Paper7.FinitePrecisionMarkerConflicts

/-! Products of the real polynomial disagreement factors give one
power of two per disagreeing row, prior to each packet's coefficient
extraction and every source-moment multiplication. -/

namespace Paper7.MenuRows

open FinitePrecision NativeCauchy FiniteTiles NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket NativeNetwork Finset
open scoped BigOperators

variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups)
  {R:Type} [CommRing R] (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

noncomputable def mistake (p:Fin B) (g:Fin groups) (x:PBits L p g) (i:Fin (L.rows p g)) : ℕ :=
  if x.1 i=shifted L t p g i x.2 then 0 else 1

noncomputable def total (g:Fin groups) (X:Bits L g) : ℕ := ∑p,∑i,mistake L t p g (packetBits L g X p) i

theorem polynomial_power (φ:TruncatedProbeMenu.Base→+*R) (lab:Printed L s) (atLevel:Active d t)
    (p:Fin B) (g:Fin groups) (x:PBits L p g) :
    MvPolynomial.C ((2:R)^(∑i,mistake L t p g x i))∣rowPolynomial (n:=n) L s small t z p g x := by
  classical
  rw [rowPolynomial,map_pow,←prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd;intro i _
  by_cases h:x.1 i=shifted L t p g i x.2
  · simp [mistake,h]
  · simpa only [mistake,if_neg h,pow_one] using even_factor L s small t z φ lab atLevel p g i x h

theorem packet_power (φ:TruncatedProbeMenu.Base→+*R) (lab:Printed L s) (atLevel:Active d t)
    (β:Address s d n) (p:Fin B) (g:Fin groups) (x:PBits L p g) :
    (2:R)^(∑i,mistake L t p g x i)∣entry L s small t z β p g x :=
  dvd_mul_of_dvd_left ((MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp
    (polynomial_power L s small t z φ lab atLevel p g x) (β p g)) _

theorem group_power (φ:TruncatedProbeMenu.Base→+*R) (lab:Printed L s) (atLevel:Active d t)
    (old:(g:Fin groups)→Bits L g→R) (β:Address s d n) (g:Fin groups) (k:ℕ)
    (count:∀X:Bits L g,old g X≠0→k≤total L t g X) :
    (2:R)^k∣value L s small t z old β g := by
  unfold value
  apply dvd_sum;intro X _
  by_cases h:old g X=0
  · simp [h]
  · apply dvd_mul_of_dvd_right
    apply (pow_dvd_pow (2:R) (count X h)).trans
    rw [total,←prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun p _=>packet_power L s small t z φ lab atLevel β p g _

include small in
theorem matching_group (lab:Printed L s) (atLevel:Active d t)
    (p:Fin B) (g h:Fin groups) (i:Fin (L.rows p g)) (r:Tile d) (j:Fin (L.cols p h r))
    (eqn:node (origin a) t=(G.colSlot p (L.colAt p ⟨h,r,j⟩)).val -
      (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val) : h=g := by
  by_contra ne
  have hg:src s p r≠g:=(lab.col p h r j) ▸ ne
  apply address_cross L s lab small t atLevel p g i r hg
  have hit:gap t (address G (L.rowAt p ⟨g,i⟩) (L.colAt p ⟨h,r,j⟩))=0 := by
    rw [←address_gap G] at eqn
    simp only [node,gap] at eqn ⊢;omega
  have off:=real_offset L small t p g h i r j
  rw [hit] at off
  exact ⟨(L.indices p h r j:ℤ),by exact_mod_cast (show gap t (FiniteTiles.anchor L small p g i r)=
    ((2^(d+1):ℕ):ℤ)*(L.indices p h r j:ℤ) by omega)⟩

#print axioms group_power
#print axioms matching_group

end Paper7.MenuRows
