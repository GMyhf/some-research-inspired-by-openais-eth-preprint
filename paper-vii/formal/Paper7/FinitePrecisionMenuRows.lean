import Paper7.FinitePrecisionMenuParity
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual polynomial factor at each physical row of a grouped
child, reduced modulo two before extracting any targeted mode. -/

namespace Paper7.MenuRows

open FinitePrecision NativePackets NativeTiles NativeCauchy FiniteTiles ModeLabels SelectedRows NativePacketSum Finset
open scoped BigOperators

variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups)
  {R:Type} [CommRing R] (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

def Hit (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (j:Cols L p g) : Prop :=
  node (origin a) t=(G.colSlot p (L.colAt p ⟨g,j.1,j.2⟩)).val -
    (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val

theorem hit_unique (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) {j k:Cols L p g}
    (hj:Hit L t p g i j) (hk:Hit L t p g i k) : j=k := by
  have e:=hj.symm.trans hk
  have slot : G.colSlot p (L.colAt p ⟨g,j.1,j.2⟩)=G.colSlot p (L.colAt p ⟨g,k.1,k.2⟩) := by
    apply Fin.ext;omega
  exact eq_of_heq (Sigma.mk.inj_iff.mp ((L.colAt p).injective (G.col_inj p slot))).2

noncomputable def shifted (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (x:Cols L p g→Bool) : Bool := by
  classical exact decide (∃j,Hit L t p g i j ∧ x j=true)

theorem shifted_hit (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (x:Cols L p g→Bool)
    (j:Cols L p g) (hj:Hit L t p g i j) : shifted L t p g i x=x j := by
  classical
  cases hx:x j with
  | false =>
    simp only [shifted,decide_eq_false_iff_not]
    rintro ⟨k,hk,hxk⟩
    exact Bool.false_ne_true (hx.symm.trans ((congrArg x (hit_unique L t p g i hj hk)).trans hxk))
  | true => simp only [shifted,decide_eq_true_eq];exact ⟨j,hj,hx⟩

theorem shifted_missing (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (x:Cols L p g→Bool)
    (missing:∀j,¬Hit L t p g i j) : shifted L t p g i x=false := by
  classical
  simp only [shifted,decide_eq_false_iff_not]
  rintro ⟨j,hj,_⟩;exact missing j hj

theorem physical_routing (matrix:∀p i j,weights G t z p i j=
      if node (origin a) t=(G.colSlot p j).val-(G.rowSlot p i).val then 1 else 0) (lab:Printed L s) (p:Fin B) (g:Fin groups)
    (i:Fin (L.rows p g)) (x:Cols L p g→Bool) :
    localVal L s t z p g i x=bitR R (shifted L t p g i x) := by
  classical
  have row : localVal L s t z p g i x=
      ∑j:Cols L p g,if Hit L t p g i j then bitR R (x j) else 0 := by
    rw [Fintype.sum_sigma,localVal]
    apply sum_congr rfl;intro r _
    by_cases h:src s p r=g
    · rw [if_pos h,tileValue]
      apply sum_congr rfl;intro j _
      rw [matrix]
      by_cases matchSlot:Hit L t p g i ⟨r,j⟩ <;> simp [Hit] at matchSlot <;> simp [Hit,matchSlot]
    · rw [if_neg h]
      symm;apply sum_eq_zero
      intro j _;exact (h (lab.col p g r j).symm).elim
  rw [row]
  by_cases h:∃j,Hit L t p g i j
  · obtain ⟨j,hj⟩:=h
    rw [shifted_hit L t p g i x j hj,sum_eq_single j,if_pos hj]
    · intro k _ hk;rw [if_neg (fun q=>hk (hit_unique L t p g i q hj))]
    · simp
  · rw [shifted_missing L t p g i x (fun j q=>h ⟨j,q⟩)]
    change _=0
    apply sum_eq_zero;intro j _;rw [if_neg (fun q=>h ⟨j,q⟩)]

theorem physical_read (two:(2:R)=0) (lab:Printed L s) (p:Fin B) (g:Fin groups)
    (i:Fin (L.rows p g)) (x:Cols L p g→Bool) :
    localVal L s t z p g i x=bitR R (shifted L t p g i x) :=
  physical_routing L s t z (MenuParity.entry_of_two two G t z) lab p g i x

theorem map_weight {K:Type} [CommRing K] (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*K)
    (p:Fin B) (i:Fin (G.rows p)) (j:Fin (G.cols p)) :
    ψ (weights G t z p i j)=weights G t (ψ z) p i j := by
  have hd:IsUnit (oddDen (origin a):R):=by simpa using (base_odd _ (denominator_odd_part (origin a))).map φ
  unfold weights
  rw [probe_eval,probe_eval,←map_local ψ _ _ _ hd,Polynomial.eval_map,Polynomial.eval₂_hom]

theorem map_localVal {K:Type} [CommRing K] (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*K)
    (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (x:Cols L p g→Bool) :
    ψ (localVal L s t z p g i x)=localVal L s t (ψ z) p g i x := by
  simp only [localVal,tileValue,map_sum,apply_ite ψ,map_zero,map_mul,map_weight t z φ ψ,bitR,map_one]

noncomputable def rowFactor (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (x:PBits L p g) :
    MvPolynomial (Target s p g d n) R :=
  literal (x.1 i) (affine (localVal L s t z p g i x.2) (targetCoeff L s small t z p g i))

/-- Reduction of the actual local-mode polynomial is the agreement
indicator of its row spin and its uniquely addressed unwrapped column. -/
theorem residue {K:Type} [CommRing K] (two:(2:K)=0) (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*K)
    (lab:Printed L s) (atLevel:Active d t) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (x:PBits L p g) :
    MvPolynomial.map ψ (rowFactor (n:=n) L s small t z p g i x)=
      if x.1 i=shifted L t p g i x.2 then 1 else 0 := by
  classical
  have zeroCoeff (v:Target s p g d n) : ψ (targetCoeff L s small t z p g i v)=0 := by
    obtain ⟨c,hc⟩:=real_weight L small t z p g i v.1.val v.2.val
      (address_cross L s lab small t atLevel p g i _ v.1.property.1)
    change ψ (coefAt L small t z p g i _ _)=0
    rw [hc,map_mul,map_pow,map_ofNat,two,zero_pow (by omega),zero_mul]
  simp only [rowFactor,literal,apply_ite (MvPolynomial.map ψ),map_sub,map_one,affine,map_add,map_sum,
    map_mul,MvPolynomial.map_X,MvPolynomial.map_C,zeroCoeff,map_zero,zero_mul,sum_const_zero,add_zero,
    map_localVal L s t z φ ψ,physical_read L s t (ψ z) two lab]
  cases x.1 i <;> cases shifted L t p g i x.2 <;> simp [bitR]

theorem even_factor (φ:TruncatedProbeMenu.Base→+*R) (lab:Printed L s) (atLevel:Active d t)
    (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (x:PBits L p g)
    (bad:x.1 i≠shifted L t p g i x.2) :
    MvPolynomial.C (2:R)∣rowFactor (n:=n) L s small t z p g i x := by
  let I:=Ideal.span ({(2:R)}:Set R)
  let ψ:=Ideal.Quotient.mk I
  have iff0 (w:R) : ψ w=0 ↔ 2∣w:=Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have two : (2:R⧸I)=0:=by simpa only [map_ofNat] using (iff0 2).mpr (dvd_refl _)
  apply (MvPolynomial.C_dvd_iff_map_hom_eq_zero ψ _ iff0 _).mpr
  rw [residue L s small t z two φ ψ lab atLevel,if_neg bad]

#print axioms physical_read
#print axioms even_factor

end Paper7.MenuRows
