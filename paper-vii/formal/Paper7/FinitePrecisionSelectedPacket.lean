import Paper7.FinitePrecisionSelectedRows
import Paper7.AlgebraNativeChild

/-! Actual finite-ring packet entry at a specified exponent address.
The target coefficient uses a finite row enumeration. Source powers
are evaluated on the real columns of this packet alone. -/

namespace Paper7.SelectedPacket

open FinitePrecision NativePackets NativeTiles NativePacketSum FiniteTiles ModeLabels SelectedRows Finset
open scoped BigOperators

variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups) {R:Type} [CommRing R]
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

noncomputable def sourcePowers (β:Address s d n) (p:Fin B) (g:Fin groups) (x:PBits L p g) : R :=
  ∏h:Fin groups,∏v:Target s p h d n,if src s p v.1.val=g then
    (SelectedRows.measurement L p g v.1.val v.2.val x.2)^((β p h) v) else 1

noncomputable def entry (β:Address s d n) (p:Fin B) (g:Fin groups) (x:PBits L p g) : R :=
  MvPolynomial.coeff (β p g) (rowPolynomial L s small t z p g x)*sourcePowers L s β p g x

noncomputable def computed (β:Address s d n) (p:Fin B) (g:Fin groups) (x:PBits L p g) : R :=
  ModeChoices.coefficient (β p g) (fun i=>if x.1 i then localVal L s t z p g i x.2 else 1-localVal L s t z p g i x.2)
    (fun i v=>if x.1 i then targetCoeff L s small t z p g i v else -targetCoeff L s small t z p g i v)*
  sourcePowers L s β p g x

theorem computed_entry (β:Address s d n) (p:Fin B) (g:Fin groups) (x:PBits L p g) :
    computed L s small t z β p g x=entry L s small t z β p g x := by
  rw [entry,computed,rowPolynomial,ModeChoices.coeff_rows]

def localWeight (β:Address s d n) (p:Fin B) (g:Fin groups) :=
  ModeChoices.weight (fun v:Target s p g d n=>v.2.val+1) (β p g)

theorem entry_weight (h:Printed L s) (atLevel:Active d t) (β:Address s d n) (p:Fin B) (g:Fin groups) (x:PBits L p g) :
    (2:R)^(localWeight s β p g)∣entry L s small t z β p g x :=
  dvd_mul_of_dvd_left (row_weight L s small t z h atLevel p g x _) _

abbrev Block (B groups:ℕ) := Fin B × Fin groups
abbrev Modes (s:Symbols B groups) (d n:ℕ) (b:Block B groups) := Target s b.1 b.2 d n

def source (b:Block B groups) (v:Modes s d n b) : Fin groups := src s b.1 v.1.val

noncomputable def polynomial (b:Block B groups) (x:Bits L b.2) : MvPolynomial (Modes s d n b) R :=
  rowPolynomial L s small t z b.1 b.2 (packetBits L b.2 x b.1)

noncomputable def measure (b:Block B groups) (v:Modes s d n b) (x:Bits L (source s b v)) : R :=
  SelectedRows.measurement L b.1 (source s b v) v.1.val v.2.val (packetBits L _ x b.1).2

def fromPick {M:ℕ} (β:Pick (Modes s d n) M) : Address s d n := fun p g=>(β (p,g)).val

noncomputable def value (old:(g:Fin groups)→Bits L g→R) (β:Address s d n) (g:Fin groups) : R :=
  ∑x:Bits L g,old g x*∏p,entry L s small t z β p g (packetBits L g x p)

theorem grouped_child (old:(g:Fin groups)→Bits L g→R) {M:ℕ} (β:Pick (Modes s d n) M) (g:Fin groups) :
    child Prod.snd (source s) (polynomial L s small t z) (measure L s) old β g=
    value L s small t z old (fromPick s β) g := by
  classical
  unfold child value
  apply sum_congr rfl;intro x _
  simp only [entry,prod_mul_distrib,←mul_assoc]
  congr 1
  · congr 1
    unfold localProduct
    rw [Fintype.prod_prod_type]
    apply prod_congr rfl;intro p _
    rw [prod_eq_single g]
    · simp [polynomial,fromPick]
    · intro j _ hj;exact dif_neg hj
    · simp
  · unfold localProduct sourcePowers
    rw [Fintype.prod_sigma,Fintype.prod_prod_type]
    apply prod_congr rfl;intro p _
    apply prod_congr rfl;intro h _
    apply prod_congr rfl;intro v _
    split
    next eq=>
      change src s p v.1.val=g at eq
      subst g
      rw [if_pos rfl]
      rfl
    next neq=>
      change src s p v.1.val≠g at neq
      rw [if_neg neq]

theorem value_weight (h:Printed L s) (atLevel:Active d t) (old:(g:Fin groups)→Bits L g→R)
    (β:Address s d n) (g:Fin groups) :
    (2:R)^(∑p,localWeight s β p g)∣value L s small t z old β g := by
  unfold value
  apply dvd_sum;intro x _
  apply dvd_mul_of_dvd_right
  rw [←prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun p _=>entry_weight L s small t z h atLevel β p g _

theorem assignment_bound (p:Fin B) (g:Fin groups) :
    Fintype.card (PBits L p g)≤2^(2*(2^a)) := by
  classical
  have rowInj : Function.Injective (fun i:Fin (L.rows p g)=>G.rowSlot p (L.rowAt p ⟨g,i⟩)) := by
    intro i j eq
    have t := (L.rowAt p).injective (G.row_inj p eq)
    exact eq_of_heq (Sigma.mk.inj_iff.mp t).2
  have colInj : Function.Injective (fun i:Cols L p g=>G.colSlot p (L.colAt p ⟨g,i⟩)) := by
    intro i j eq
    have t := (L.colAt p).injective (G.col_inj p eq)
    exact eq_of_heq (Sigma.mk.inj_iff.mp t).2
  have hr:=Fintype.card_le_of_injective _ rowInj
  have hc:=Fintype.card_le_of_injective _ colInj
  simp only [Fintype.card_fin] at hr hc
  simp only [PBits,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem enumeration_bound (p:Fin B) (g:Fin groups) :
    Fintype.card (Fin (L.rows p g)→Option (Target s p g d n))≤(2^(d+1)*n+1)^(2^a) := by
  classical
  have rowInj : Function.Injective (fun i:Fin (L.rows p g)=>G.rowSlot p (L.rowAt p ⟨g,i⟩)) := by
    intro i j eq
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((L.rowAt p).injective (G.row_inj p eq))).2
  have hr:=Fintype.card_le_of_injective _ rowInj
  simp only [Fintype.card_fin] at hr
  rw [ModeChoices.enumeration_count,Fintype.card_fin]
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (ModeLabels.count s p g n) _) _).trans
    (Nat.pow_le_pow_right (by omega) hr)

#print axioms computed_entry
#print axioms grouped_child
#print axioms value_weight
#print axioms assignment_bound
#print axioms enumeration_bound

end Paper7.SelectedPacket
