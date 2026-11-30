import Paper7.FinitePrecisionMarkerGeometry

/-! Markers as actual unary clause tables, all-one variables and one
binary equality table per component. Every numerical packet mode and
group is controlled on every summand with nonzero original tables. -/

namespace Paper7.MarkerGeometry

open FinitePrecision NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows SelectedPacket MarkerBatch MenuRows Finset
open scoped BigOperators

variable {a B d groups K n:ℕ} {G:Layout a B} {L:TileMap G d groups} {s:Symbols B groups}
  (M:Placement L s K) (lab:Printed L s) {R:Type} [CommRing R]

def bval (b:Bool):Bit:=bitR Bit b

theorem bval_equal (b c:Bool) : bval b=bval c ↔ b=c := by
  cases b <;> cases c <;> decide

/-- One pin at the canonical end of every pair, and an all-one table
at its other end. -/
noncomputable def clauseRows {g:Fin groups} (X:Bits L g) : R :=
  ∏w:RowSlots M g,∏v:Batch a,
    if ell (encode w.val.2) v.1 v.2=0 ∧ bval (rowSpin M lab X w v)≠sign v.2 then 0 else 1

/-- Each equality table is included once, at its canonical end. -/
noncomputable def equalityCols {g:Fin groups} (X:Bits L g) : R :=
  ∏w:ColSlots M g,∏v:Batch a,
    if ell (encode w.val.2) v.1 v.2=0 ∧
      colSpin M lab X w v≠colSpin M lab X w (v.1,v.2+u (encode w.val.2)) then 0 else 1

noncomputable def marked (rest:(g:Fin groups)→Bits L g→R) (g:Fin groups) (X:Bits L g) :=
  rest g X*clauseRows M lab X*equalityCols M lab X

theorem pins_of_supported {rest:(g:Fin groups)→Bits L g→R} {g:Fin groups} {X:Bits L g}
    (nz:marked M lab rest g X≠0) (w:RowSlots M g) :
    Pins (encode w.val.2) (fun v=>bval (rowSpin M lab X w v)) := by
  intro b p hp
  by_contra neq
  apply nz
  have bad : clauseRows (R:=R) M lab X=0 := by
    apply prod_eq_zero (mem_univ w)
    apply prod_eq_zero (mem_univ (b,p))
    exact if_pos ⟨hp,neq⟩
  rw [marked,bad,mul_zero,zero_mul]

theorem eqs_of_supported {rest:(g:Fin groups)→Bits L g→R} {g:Fin groups} {X:Bits L g}
    (nz:marked M lab rest g X≠0) (w:ColSlots M g) :
    Equalities (encode w.val.2) (fun v=>bval (colSpin M lab X w v)) := by
  let x:=encode w.val.2
  have good (b:Vec a) (p:Pkt a) (hp:ell x b p=0) :
      colSpin M lab X w (b,p)=colSpin M lab X w (b,p+u x) := by
    by_contra neq
    apply nz
    have bad : equalityCols (R:=R) M lab X=0 := by
      apply prod_eq_zero (mem_univ w)
      apply prod_eq_zero (mem_univ (b,p))
      exact if_pos ⟨hp,neq⟩
    rw [marked,bad,mul_zero]
  intro b p
  apply congrArg bval
  by_cases h:ell x b p=0
  · exact good b p h
  · have hp:ell x b (p+u x)=0:=by
      rw [ell_own,(bit_cases _).resolve_left h];decide
    have e:=good b (p+u x) hp
    rw [columns_equal] at e;exact e.symm

noncomputable def slotMistakes (t:Word (a+1)) {g:Fin groups} (X:Bits L g) (w:RowSlots M g) :=
  ∑v:Batch a,mistake L t _ g (packetBits L g X (M.packet (w.val.1,v))) (rowIndex M lab w v)

theorem slot_lower (small:d<a) (t:Word (a+1)) (active:Active d t)
    {rest:(g:Fin groups)→Bits L g→R} {g:Fin groups} {X:Bits L g} (nz:marked M lab rest g X≠0)
    (w:RowSlots M g) : Fintype.card (Batch a)≤8*slotMistakes M lab t X w := by
  classical
  let Y:=fun v=>bval (rowSpin M lab X w v)
  have yp:Pins (encode w.val.2) Y:=pins_of_supported M lab nz w
  by_cases inside:∃y:Fin (2^a),node (origin a) t=(y.val:ℤ)-w.val.2.val
  · obtain ⟨y,hit⟩:=inside
    have diff:w.val.2≠y:=by rintro h;rw [←h,sub_self] at hit;exact active_ne_zero t active hit
    let own:=inside_owner M lab small t active w y hit
    let c:ColSlots M g:=⟨(w.val.1,y),own⟩
    let C0:=fun v=>bval (colSpin M lab X c v)
    have cp:Equalities (encode y) C0:=eqs_of_supported M lab nz c
    have eq:errors Y C0=slotMistakes M lab t X w := by
      rw [slotMistakes,Fintype.sum_prod_type]
      apply sum_congr rfl;intro b _
      apply sum_congr rfl;intro p _
      rw [mistake,inside_shift M lab t X w y hit own (b,p)]
      change indicator (bval (rowSpin M lab X w (b,p))≠bval (colSpin M lab X c (b,p)))=_
      change indicator (bval (rowSpin M lab X w (b,p))≠bval (colSpin M lab X c (b,p)))=
        (if rowSpin M lab X w (b,p)=colSpin M lab X c (b,p) then 0 else 1)
      cases rowSpin M lab X w (b,p) <;> cases colSpin M lab X c (b,p) <;> decide
    rw [←eq]
    exact inside_fraction diff yp cp
  · have outside : ∀y:Fin (2^a),node (origin a) t≠(y.val:ℤ)-w.val.2.val:=fun y hy=>inside ⟨y,hy⟩
    have eq:errors Y (fun _=>0)=slotMistakes M lab t X w := by
      rw [slotMistakes,Fintype.sum_prod_type]
      apply sum_congr rfl;intro b _
      apply sum_congr rfl;intro p _
      rw [mistake,outside_shift M lab t X w outside (b,p)]
      change indicator (bval (rowSpin M lab X w (b,p))≠0)=(if rowSpin M lab X w (b,p)=false then 0 else 1)
      cases rowSpin M lab X w (b,p) <;> decide
    have h:=outside_fraction yp
    rw [eq] at h;omega

theorem total_lower (small:d<a) (t:Word (a+1)) (active:Active d t)
    {rest:(g:Fin groups)→Bits L g→R} {g:Fin groups} {X:Bits L g} (nz:marked M lab rest g X≠0) :
    Fintype.card (RowSlots M g)*Fintype.card (Batch a)≤8*total L t g X := by
  classical
  have hs:=sum_le_sum (s:=(@univ (RowSlots M g) _)) (fun w _=>slot_lower M lab small t active nz w)
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at hs
  apply hs.trans (Nat.mul_le_mul_left 8 _)
  let f (u:(p:Fin B)×Fin (L.rows p g)):=mistake L t u.1 g (packetBits L g X u.1) u.2
  let e : RowSlots M g×Batch a ↪ ((p:Fin B)×Fin (L.rows p g)) := ⟨realRow M lab,realRow_injective M lab⟩
  have h : (∑u:RowSlots M g×Batch a,f (e u))≤∑v,f v := by
    rw [←sum_map]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _;exact Nat.zero_le _
  rw [Fintype.sum_prod_type,Fintype.sum_sigma] at h
  exact h

/-- Simultaneously in the probe value and full mode tuple, including
all non-scalar coefficients of the ambient ring. -/
theorem marked_return (small:d<a) (t:Word (a+1)) (z:R) (φ:TruncatedProbeMenu.Base→+*R) (active:Active d t)
    (rest:(g:Fin groups)→Bits L g→R) (β:Address s d n) (g:Fin groups) :
    (2:R)^(Fintype.card (RowSlots M g)*Fintype.card (Batch a)/8) ∣
      value L s small t z (marked M lab rest) β g := by
  apply group_power L s small t z φ lab active
  intro X nz;have h:=total_lower M lab small t active nz;omega

#print axioms total_lower
#print axioms marked_return

end Paper7.MarkerGeometry
