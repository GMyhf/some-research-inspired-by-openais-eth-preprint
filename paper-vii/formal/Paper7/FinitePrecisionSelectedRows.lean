import Paper7.FinitePrecisionModeLabels
import Paper7.FinitePrecisionModeChoices

/-! Physical finite-mode expansion on each two-symbol packet. Columns
in omitted slots never enter a measurement. The source and the unique
target of every weight are read from the retained binary coordinate. -/

namespace Paper7.SelectedRows

open FinitePrecision NativeCauchy NativePackets NativeTiles FiniteTiles ModeLabels NativePacketSum Finset
open scoped BigOperators

variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups) {R:Type} [CommRing R]
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

abbrev Cols (p:Fin B) (g:Fin groups) := (r:Tile d) × Fin (L.cols p g r)
abbrev PBits (p:Fin B) (g:Fin groups) := (Fin (L.rows p g)→Bool) × (Cols L p g→Bool)

def packetBits (g:Fin groups) (X:Bits L g) (p:Fin B) : PBits L p g :=
  (X.1 p,fun j=>X.2 p j.1 j.2)

abbrev Address (s:Symbols B groups) (d n:ℕ) :=
  (p:Fin B)→(g:Fin groups)→Target s p g d n→₀ℕ

def bitR (R:Type) [CommRing R] (b:Bool) : R := if b then 1 else 0

noncomputable def tileValue (p:Fin B) (g h:Fin groups) (i:Fin (L.rows p g)) (r:Tile d)
    (X:Cols L p h→Bool) : R :=
  ∑j,weights G t z p (L.rowAt p ⟨g,i⟩) (L.colAt p ⟨h,r,j⟩)*bitR R (X ⟨r,j⟩)

noncomputable def localVal (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (X:Cols L p g→Bool) : R :=
  ∑r:Tile d,if src s p r=g then tileValue L t z p g g i r X else 0

noncomputable def measurement (p:Fin B) (h:Fin groups) (r:Tile d) (k:ℕ) (X:Cols L p h→Bool) : R :=
  ∑j:Fin (L.cols p h r),(L.indices p h r j:R)^k*bitR R (X ⟨r,j⟩)

noncomputable def targetCoeff (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (v:Target s p g d n) : R :=
  coefAt L small t z p g i v.1.val v.2.val

theorem rows_by_tile (h:Printed L s) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g))
    (X:(g:Fin groups)→Bits L g) :
    form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩)=
      ∑r:Tile d,tileValue L t z p g (src s p r) i r (packetBits L _ (X _) p).2 := by
  classical
  let k:=L.rowAt p ⟨g,i⟩
  have eq : form G (weights G t z) p (joinC L X p) k=
      ∑u:Fin groups,∑r:Tile d,tileValue L t z p g u i r (packetBits L u (X u) p).2 := by
    rw [form,←(L.colAt p).sum_comp,Fintype.sum_sigma]
    apply sum_congr rfl;intro u _
    rw [Fintype.sum_sigma]
    apply sum_congr rfl;intro r _
    apply sum_congr rfl;intro j _
    simp only [joinC_at,packetBits,bitR,k]
    split <;> simp
  change form G (weights G t z) p (joinC L X p) k=_
  rw [eq,sum_comm]
  apply sum_congr rfl;intro r _
  apply sum_eq_single (src s p r)
  · intro u _ hu
    apply sum_eq_zero
    intro j _
    exact (hu (h.col p u r j)).elim
  · simp

theorem tile_modes (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^(n+1)=0)
    (h:Printed L s) (atLevel:Active d t) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g))
    (r:Tile d) (other:src s p r≠g) (X:Cols L p (src s p r)→Bool) :
    tileValue L t z p g (src s p r) i r X=∑k:Fin n,
      coefAt L small t z p g i r k.val * measurement L (R:=R) p (src s p r) r k.val X := by
  have cross:=address_cross L s h small t atLevel p g i r other
  unfold tileValue measurement
  simp_rw [real_expansion L φ n hp small t z p g (src s p r) i r _ cross,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem reconstruct (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^(n+1)=0)
    (h:Printed L s) (atLevel:Active d t) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g))
    (X:(g:Fin groups)→Bits L g) :
    form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩)=
      localVal L s t z p g i (packetBits L g (X g) p).2+
      ∑v:Target s p g d n,targetCoeff L s small t z p g i v*
        measurement L p (src s p v.1.val) v.1.val v.2.val (packetBits L _ (X _) p).2 := by
  classical
  rw [rows_by_tile L s t z h,localVal,Fintype.sum_prod_type]
  let val (r:Tile d) := ∑k:Fin n,coefAt L small t z p g i r k.val*
    measurement L p (src s p r) r k.val (packetBits L _ (X _) p).2
  have sub : (∑r:{r:Tile d // Crossing s p g r},val r.val)=
      ∑r:Tile d,if Crossing s p g r then val r else 0 := by
    rw [←sum_filter]
    exact (Finset.sum_subtype (p:=Crossing s p g) (univ.filter (Crossing s p g)) (by simp) val).symm
  change _=_+∑r:{r:Tile d // Crossing s p g r},val r.val
  rw [sub,←sum_add_distrib]
  apply sum_congr rfl;intro r _
  by_cases e:src s p r=g
  · have no : ¬Crossing s p g r:=fun v=>v.1 e
    simp only [if_pos e,if_neg no,add_zero]
    exact congrArg (fun h=>tileValue L t z p g h i r (packetBits L h (X h) p).2) e
  · have yes:Crossing s p g r:=(cross_of_other L s h p g i r e).1
    simp only [if_neg e,if_pos yes,zero_add,val]
    exact tile_modes L s small t z φ hp h atLevel p g i r e _

noncomputable def rowPolynomial (p:Fin B) (g:Fin groups) (x:PBits L p g) :
    MvPolynomial (Target s p g d n) R :=
  ∏i,literal (x.1 i) (affine (localVal L s t z p g i x.2) (targetCoeff L s small t z p g i))

theorem evaluated_rows (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^(n+1)=0)
    (h:Printed L s) (atLevel:Active d t) (p:Fin B) (g:Fin groups) (X:(g:Fin groups)→Bits L g) :
    MvPolynomial.eval (fun v:Target s p g d n=>measurement L p (src s p v.1.val) v.1.val v.2.val
      (packetBits L _ (X _) p).2) (rowPolynomial L s small t z p g (packetBits L g (X g) p))=
      ∏i,if (X g).1 p i then form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩)
          else 1-form G (weights G t z) p (joinC L X p) (L.rowAt p ⟨g,i⟩) := by
  simp only [rowPolynomial,map_prod,literal,apply_ite (MvPolynomial.eval _),map_sub,map_one,
    affine,map_add,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
    reconstruct L s small t z φ hp h atLevel,packetBits]

theorem row_weight (h:Printed L s) (atLevel:Active d t) (p:Fin B) (g:Fin groups)
    (x:PBits L p g) (β:Target s p g d n→₀ℕ) :
    (2:R)^(ModeChoices.weight (fun v:Target s p g d n=>v.2.val+1) β)∣
      MvPolynomial.coeff β (rowPolynomial L s small t z p g x) := by
  apply ModeChoices.literal_weight
  intro i v
  exact real_weight L small t z p g i v.1.val v.2.val (address_cross L s h small t atLevel p g i _ v.1.property.1)

theorem row_degree (p:Fin B) (g:Fin groups) (x:PBits L p g) :
    (rowPolynomial (n:=n) L s small t z p g x).totalDegree≤L.rows p g := by
  apply (MvPolynomial.totalDegree_finset_prod ..).trans
  calc
    _≤∑_i:Fin (L.rows p g),1 := by
      apply sum_le_sum;intro i _
      unfold literal
      split
      · exact NativePacketSum.affine_degree ..
      · exact (MvPolynomial.totalDegree_sub ..).trans (max_le (by simp) (NativePacketSum.affine_degree ..))
    _=_ := by simp

#print axioms rows_by_tile
#print axioms reconstruct
#print axioms evaluated_rows
#print axioms row_weight

end Paper7.SelectedRows
