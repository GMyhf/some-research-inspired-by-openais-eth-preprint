import Paper7.FinitePrecisionExposingWindow

/-! Full probe versus its actual zero-mode children: nonzero exponent
addresses have a zero coefficient, at every mesh with precision one
and at zero probe for arbitrary supported precision. -/

namespace Paper7.ZeroMode

open FinitePrecision NativePackets NativeTiles NativeCauchy NativeNetwork NativePacketSum NativeObstruction
  ModeLabels SelectedRows SelectedPacket FiniteTiles Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {a B d r n:ℕ} {R:Type} [CommRing R] {N:Net R} (F:Packing N a B) (O:Ownership F d r)
  (s:Symbols B r) (small:d<a) (t:Word (a+1)) (z:R)

abbrev NoCross := ∀(p:Fin B) (g:Fin r) (i:Fin (O.tiles.rows p g)) (v:Target s p g d n),
  targetCoeff O.tiles s small t z p g i v=0

theorem parity_cross (two:(2:R)=0) (lab:Printed O.tiles s) (ac:Active d t) : NoCross (n:=n) F O s small t z := by
  intro p g i v
  have x:=real_weight O.tiles small t z p g i v.1.val v.2.val (address_cross O.tiles s lab small t ac p g i _ v.1.property.1)
  rw [two,zero_pow (by omega)] at x
  exact zero_dvd_iff.mp x

def zeroPick : Pick (Modes s d n) (wires F.P):=fun _=>⟨0,by simp⟩

theorem only_mode (no:NoCross (n:=n) F O s small t z) (β:Pick (Modes s d n) (wires F.P))
    (nonzero:β≠zeroPick F s) : (∏g,contraction (SelectedRecurrence.childNet s small t z F O (fromPick s β) g))=0 := by
  classical
  obtain ⟨⟨p,g⟩,non⟩:∃b,(β b).val≠0:=by
    by_contra! h;exact nonzero (funext (fun i=>Subtype.ext (h i)))
  apply prod_eq_zero (mem_univ g)
  rw [SelectedRecurrence.child_value,SelectedPacket.value]
  apply sum_eq_zero;intro x _
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ p)
  unfold SelectedPacket.entry;apply mul_eq_zero_of_left
  let v (i:Fin (O.tiles.rows p g)):=localVal O.tiles s t z p g i (packetBits O.tiles g x p).2
  let b (i:Fin (O.tiles.rows p g)):=(packetBits O.tiles g x p).1 i
  have same : rowPolynomial (n:=n) O.tiles s small t z p g (packetBits O.tiles g x p)=
      MvPolynomial.C (∏i,if b i then v i else 1-v i) := by
    rw [rowPolynomial,map_prod]
    apply prod_congr rfl;intro i _
    simp only [affine,no p g i,map_zero,zero_mul,sum_const_zero,add_zero,literal,apply_ite MvPolynomial.C,map_sub,map_one,b,v]
  rw [same,MvPolynomial.coeff_C]
  exact if_neg (fun e=>non e.symm)

theorem complete (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^(n+1)=0) (lab:Printed O.tiles s) (ac:Active d t)
    (no:NoCross (n:=n) F O s small t z) :
    deformation F.P (leftValue F) (rightValue F) (weights F.P t z)=
      ∏g,contraction (SelectedRecurrence.childNet s small t z F O (empty s d n) g) := by
  classical
  rw [SelectedRecurrence.actual_children (n:=n) s small t z F O φ hp lab ac,sum_eq_single (zeroPick F s)]
  · have pass:totalDegreeOf (zeroPick (d:=d) (n:=n) F s)≤wires F.P ∧
        SelectedRecurrence.weight s (fromPick s (zeroPick (d:=d) (n:=n) F s))<n+1:=by
      simp [zeroPick,totalDegreeOf,SelectedRecurrence.weight,localWeight,fromPick,ModeChoices.weight]
    rw [if_pos pass];rfl
  · intro β _ ne;split
    · exact only_mode F O s small t z no β ne
    · rfl
  · simp

#print axioms only_mode
#print axioms complete

end Paper7.ZeroMode
