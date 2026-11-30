import Paper7.FinitePrecisionMarkedGraph

/-! The integral local chart itself has a power of two per forced
disagreement. The argument applies before finite mode truncation, even
over the odd-localized coefficient polynomial ring. -/

namespace Paper7.MenuDirect

open FinitePrecision NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows NativeNetwork
  MarkerBatch MarkerGeometry MarkerHost MenuRows Finset
open scoped BigOperators

variable {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups) {R:Type} [CommRing R]
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

include small in
theorem full_read (two:(2:R)=0) (lab:Printed L s) (atLevel:Active d t)
    (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (X:(h:Fin groups)→Bits L h) :
    form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩)=
      bitR R (shifted L t p g i (packetBits L g (X g) p).2) := by
  rw [←physical_read L s t z two lab,rows_by_tile L s t z lab,localVal]
  apply sum_congr rfl;intro r _
  by_cases same:src s p r=g
  · rw [if_pos same]
    exact congrArg (fun h=>tileValue L t z p g h i r (packetBits L h (X h) p).2) same
  · rw [if_neg same,tileValue]
    apply sum_eq_zero;intro j _
    rw [MenuParity.entry_of_two two,if_neg (fun hit=>same (matching_group L s small t lab atLevel p g _ i r j hit)),zero_mul]

include small in
theorem full_even (φ:TruncatedProbeMenu.Base→+*R) (lab:Printed L s) (atLevel:Active d t) (p:Fin B) (g:Fin groups)
    (i:Fin (L.rows p g)) (X:(h:Fin groups)→Bits L h)
    (bad:(X g).1 p i≠shifted L t p g i (packetBits L g (X g) p).2) :
    (2:R)∣(if (X g).1 p i then form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩)
      else 1-form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩)) := by
  let I:=Ideal.span ({(2:R)}:Set R)
  let ψ:=Ideal.Quotient.mk I
  have eq0 (w:R) : ψ w=0 ↔ 2∣w:=Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have two:(2:R⧸I)=0:=by simpa only [map_ofNat] using (eq0 2).mpr (dvd_refl _)
  apply (eq0 _).mp
  have formMap : ψ (form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩))=
      form G (weights G t (ψ z)) p (joinC L X p) (L.rowAt p ⟨g,i⟩) := by
    simp only [form,map_sum,apply_ite ψ,map_weight t z φ ψ,map_zero]
  simp only [apply_ite ψ,map_sub,map_one,formMap,full_read L s small t (ψ z) two lab atLevel]
  cases he:(X g).1 p i <;> cases hf:shifted L t p g i (packetBits L g (X g) p).2 <;> simp_all [bitR]

include small in
theorem full_product (φ:TruncatedProbeMenu.Base→+*R) (lab:Printed L s) (atLevel:Active d t)
    (X:(g:Fin groups)→Bits L g) :
    (2:R)^(∑g,total L t g (X g))∣
      ∏p,∏i,if joinR L X p i then form G (weights G t z) p (joinC L X p) i
        else 1-form G (weights G t z) p (joinC L X p) i := by
  classical
  let f (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) :=
    if (X g).1 p i then form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩)
    else 1-form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩)
  have block (p:Fin B) : (∏i,if joinR L X p i then form G (weights G t z) p (joinC L X p) i
      else 1-form G (weights G t z) p (joinC L X p) i)=∏g,∏i,f p g i := by
    rw [←(L.rowAt p).prod_comp,Fintype.prod_sigma]
    simp only [joinR_at,f]
  simp_rw [block,total]
  rw [sum_comm,←prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd;intro p _
  rw [←prod_pow_eq_pow_sum];apply prod_dvd_prod_of_dvd;intro g _
  rw [←prod_pow_eq_pow_sum];apply prod_dvd_prod_of_dvd;intro i _
  by_cases h:(X g).1 p i=shifted L t p g i (packetBits L g (X g) p).2
  · change (2:R)^(if (X g).1 p i=_ then 0 else 1)∣_
    simp only [if_pos h,pow_zero,one_dvd]
  · change (2:R)^(if (X g).1 p i=_ then 0 else 1)∣_
    rw [if_neg h,pow_one]
    exact full_even L s small t z φ lab atLevel p g i X h

variable {K:ℕ} {N:Net R} (F:Packing (MarkerHost.host N K a) a B) (O:Ownership F d groups)
  (M:Placement O.tiles s K) (lab:Printed O.tiles s)

include small in
theorem whole (real:Realizes F O M lab) (φ:TruncatedProbeMenu.Base→+*R) (active:Active d t) :
    (2:R)^(∑g,Fintype.card (RowSlots M g)*Fintype.card (Batch a)/8)∣
      deformation F.P (leftValue F) (rightValue F) (weights F.P t z) := by
  classical
  rw [deformation,←Fintype.sum_prod_type',←(bitEquiv O.tiles).sum_comp]
  apply dvd_sum;intro X _
  change _∣(leftValue F (joinR O.tiles X)*rightValue F (joinC O.tiles X))*
    ∏p,∏i,if joinR O.tiles X p i then form F.P (weights F.P t z) p (joinC O.tiles X p) i
      else 1-form F.P (weights F.P t z) p (joinC O.tiles X p) i
  by_cases zero:leftValue F (joinR O.tiles X)*rightValue F (joinC O.tiles X)=0
  · rw [zero,zero_mul];exact dvd_zero _
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow (2:R) _).trans (full_product O.tiles s small t z φ lab active X)
  apply sum_le_sum;intro g _
  let old:=inherited O.tiles (retainedRow F O) (retainedCol F O)
  have hr (h:Fin groups) : splitRows O.tiles (joinR O.tiles X) h=(X h).1:=by funext p i;exact joinR_at O.tiles X p h i
  have hc (h:Fin groups) : splitCols O.tiles (joinC O.tiles X) h=(X h).2:=by funext p r j;exact joinC_at O.tiles X p h r j
  have nz:old g (X g)≠0:=by
    intro hz;apply zero
    rw [split_old_row F O,split_old_col F O]
    simp_rw [hr,hc,←prod_mul_distrib]
    exact prod_eq_zero (mem_univ g) hz
  have cr:clauseRows (R:=R) M lab (X g)=1:=by
    apply prod_eq_one;intro w _;apply prod_eq_one;intro v _
    exact if_neg (fun ⟨c,ne⟩=>ne (old_pins F O M lab real (X g) nz w v.1 v.2 c))
  have qc:equalityCols (R:=R) M lab (X g)=1:=by
    apply prod_eq_one;intro w _;apply prod_eq_one;intro v _
    exact if_neg (fun ⟨_,ne⟩=>ne ((bval_equal ..).mp (old_equalities F O M lab real (X g) nz w v.1 v.2)))
  have nt:marked M lab old g (X g)≠0:=by simpa [marked,cr,qc] using nz
  have hh:=total_lower M lab small t active nt
  omega

#print axioms full_product
#print axioms whole

end Paper7.MenuDirect
