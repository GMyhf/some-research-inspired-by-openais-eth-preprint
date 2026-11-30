import Paper7.FinitePrecisionSelectedPacket

/-! The printed finite-ring recurrence. Weighted addresses beyond the
working precision vanish in the product of actual child contractions. -/

namespace Paper7.SelectedRecurrence

open FinitePrecision NativePackets NativeTiles NativePacketSum ModeLabels SelectedRows SelectedPacket NativeNetwork Finset
open scoped BigOperators

variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups) {R:Type} [CommRing R]
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

def weight (β:Address s d n) := ∑g,∑p,localWeight s β p g

theorem overflow (h:Printed L s) (atLevel:Active d t) (hp:(2:R)^(n+1)=0)
    (old:(g:Fin groups)→Bits L g→R) (β:Address s d n) (high:n+1≤weight s β) :
    (∏g,value L s small t z old β g)=0 := by
  have dv : (2:R)^(weight s β)∣∏g,value L s small t z old β g := by
    rw [weight,←prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun g _=>value_weight L s small t z h atLevel old β g
  exact zero_dvd_iff.mp (hp ▸ (pow_dvd_pow (2:R) high).trans dv)

theorem weighted_step (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^(n+1)=0)
    (h:Printed L s) (atLevel:Active d t) (A:(g:Fin groups)→RowBits L g→R) (D:(g:Fin groups)→ColBits L g→R) :
    deformation G (fun y=>∏g,A g (splitRows L y g)) (fun x=>∏g,D g (splitCols L x g)) (weights G t z)=
      ∑β:Pick (SelectedPacket.Modes s d n) (wires G),if totalDegreeOf β≤wires G ∧ weight s (fromPick s β)<n+1
        then ∏g,value L s small t z (inherited L A D) (fromPick s β) g else 0 := by
  classical
  let old:=inherited L A D
  have e:=NativePacketSum.exact Prod.snd (SelectedPacket.source s)
    (polynomial (n:=n) L s small t z) (SelectedPacket.measure L s) old (fun b=>L.rows b.1 b.2)
    (fun b x=>SelectedRows.row_degree L s small t z b.1 b.2 (packetBits L b.2 x b.1)) (wires G) (total_rows L).le
  calc
    _=∑x:(g:Fin groups)→Bits L g,(∏g,old g (x g))*∏b:Block B groups,
      MvPolynomial.eval (fun v:SelectedPacket.Modes s d n b=>SelectedPacket.measure L s b v (x (SelectedPacket.source s b v)))
        (polynomial L s small t z b (x b.2)) := by
      unfold deformation
      rw [←Fintype.sum_prod_type',←(bitEquiv L).sum_comp]
      apply sum_congr rfl;intro X _
      have hr (g:Fin groups) : splitRows L (joinR L X) g=(X g).1 := by funext p i;exact joinR_at L X p g i
      have hc (g:Fin groups) : splitCols L (joinC L X) g=(X g).2 := by funext p r j;exact joinC_at L X p g r j
      change (∏g,A g (splitRows L (joinR L X) g))*(∏g,D g (splitCols L (joinC L X) g))*
        (∏p,∏i,if joinR L X p i then form G (weights G t z) p (joinC L X p) i
          else 1-form G (weights G t z) p (joinC L X p) i)=_
      simp_rw [hr,hc,old,inherited,prod_mul_distrib]
      congr 1
      rw [Fintype.prod_prod_type]
      apply prod_congr rfl;intro p _
      rw [←(L.rowAt p).prod_comp,Fintype.prod_sigma]
      apply prod_congr rfl;intro g _
      rw [show MvPolynomial.eval (fun v:SelectedPacket.Modes s d n (p,g)=>
        SelectedPacket.measure L s (p,g) v (X (SelectedPacket.source s (p,g) v)))
        (polynomial L s small t z (p,g) (X g))=_ from evaluated_rows L s small t z φ hp h atLevel p g X]
      simp only [joinR_at]
    _=_ := by
      rw [e]
      apply sum_congr rfl;intro β _
      simp_rw [grouped_child L s small t z old β]
      by_cases hd:totalDegreeOf β≤wires G
      · by_cases hw:weight s (fromPick s β)<n+1
        · simp [hd,hw,old]
        · simp [hd,hw,overflow L s small t z h atLevel hp old (fromPick s β) (by omega)]
      · simp [hd]

variable {N:NativeNetwork.Net R} (F:NativeNetwork.Packing N a B) (O:NativeNetwork.Ownership F d groups)

private theorem local_entry (β:Address s d n) (g:Fin groups) :
    NativeNetwork.PacketLocal F O g (fun p X=>entry O.tiles s small t z β p g (packetBits O.tiles g X p)) := by
  intro p X Y hr hc
  apply congrArg (entry O.tiles s small t z β p g)
  apply Prod.ext
  · exact funext hr
  · exact funext fun j=>hc j.1 j.2

noncomputable def childNet (β:Address s d n) (g:Fin groups) : NativeNetwork.Net R :=
  attach F O g (fun p X=>entry O.tiles s small t z β p g (packetBits O.tiles g X p))
    (local_entry s small t z F O β g)

theorem child_value (β:Address s d n) (g:Fin groups) :
    contraction (childNet s small t z F O β g)=
      value O.tiles s small t z (inherited O.tiles (retainedRow F O) (retainedCol F O)) β g :=
  attached_contraction F O g _ _

theorem actual_children (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^(n+1)=0)
    (h:Printed O.tiles s) (atLevel:Active d t) :
    deformation F.P (leftValue F) (rightValue F) (weights F.P t z)=
      ∑β:Pick (SelectedPacket.Modes s d n) (wires F.P),if totalDegreeOf β≤wires F.P ∧ weight s (fromPick s β)<n+1
        then ∏g,contraction (childNet s small t z F O (fromPick s β) g) else 0 := by
  have hr:=funext (split_old_row F O)
  have hc:=funext (split_old_col F O)
  rw [hr,hc,weighted_step O.tiles s small t z φ hp h atLevel]
  simp_rw [child_value]

#print axioms weighted_step
#print axioms child_value
#print axioms actual_children

end Paper7.SelectedRecurrence
