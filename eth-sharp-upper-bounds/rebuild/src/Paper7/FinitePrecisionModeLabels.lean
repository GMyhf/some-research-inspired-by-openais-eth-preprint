import Paper7.FinitePrecisionNativeTileMap

/-! The retained dyadic level selects one bit and the two printed symbols.
Every crossing tile gets one mode of each permitted weight, even when
that tile contains no real column. -/

namespace Paper7.ModeLabels

open FinitePrecision NativeCauchy NativePackets NativeTiles FiniteTiles
open scoped BigOperators

variable {a B d groups:ℕ} {G:Layout a B} (L:TileMap G d groups)

def digit (d j:ℕ) : Bool := decide (2^d≤j%2^(d+1))

abbrev Symbols (B groups:ℕ) := Fin B→Bool→Fin groups
abbrev Tile (d:ℕ) := Fin (2^(d+1))

def src (s:Symbols B groups) (p:Fin B) (r:Tile d) := s p (digit d r.val)
def dst (s:Symbols B groups) (p:Fin B) (r:Tile d) := s p (!(digit d r.val))

structure Printed (s:Symbols B groups) : Prop where
  row : ∀p g i,g=s p (!(digit d (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val))
  col : ∀p g (r:Tile d) (_j:Fin (L.cols p g r)),g=src s p r

def Active (d:ℕ) (t:Word (a+1)) := ∃k:ℤ,node (origin a) t=(2:ℤ)^d*(2*k+1)

def Crossing (s:Symbols B groups) (p:Fin B) (g:Fin groups) (r:Tile d) :=
  src s p r≠g ∧ dst s p r=g

instance (s:Symbols B groups) (p:Fin B) (g:Fin groups) (r:Tile d) : Decidable (Crossing s p g r) :=
  inferInstanceAs (Decidable (_ ∧ _))

abbrev Target (s:Symbols B groups) (p:Fin B) (g:Fin groups) (d n:ℕ) :=
  {r:Tile d // Crossing s p g r} × Fin n

theorem count (s:Symbols B groups) (p:Fin B) (g:Fin groups) (n:ℕ) :
    Fintype.card (Target s p g d n)≤2^(d+1)*n := by
  rw [Fintype.card_prod,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_fin] using Fintype.card_subtype_le (Crossing s p g : Tile d→Prop)

theorem cross_of_other (s:Symbols B groups) (h:Printed L s)
    (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (r:Tile d) (hg:src s p r≠g) :
    Crossing s p g r ∧ digit d (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val=digit d r.val := by
  have e:=h.row p g i
  generalize hx: digit d (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val=x at e ⊢
  unfold src at hg
  unfold Crossing src dst
  generalize hy: digit d r.val=y at hg ⊢
  cases x <;> cases y <;> simp_all

theorem residue_cross (x r:ℕ) (bound:r<2^(d+1)) (bits:digit d x=digit d r)
    (u:ℤ) (active:∃k:ℤ,u=(2:ℤ)^d*(2*k+1)) :
    ¬(2:ℤ)^(d+1)∣u+(x:ℤ)-r := by
  obtain ⟨k,hk⟩:=active
  let m:=2^d
  have hm:0<m:=Nat.two_pow_pos _
  have stride : 2^(d+1)=m*2:=pow_succ _ _
  have eg : (2:ℤ)^(d+1)=(m:ℤ)*2 := by exact_mod_cast stride
  have uh : u=(m:ℤ)*(2*k+1) := by simpa only [m,Nat.cast_pow,Nat.cast_ofNat] using hk
  let v:=x%(m*2)
  let q:=x/(m*2)
  have vx : v+m*2*q=x:=Nat.mod_add_div _ _
  have vb : v<m*2:=Nat.mod_lt _ (by positivity)
  have rx : r<m*2:=stride ▸ bound
  have hbit : (m≤v)↔m≤r := by
    unfold digit at bits
    rw [Nat.mod_eq_of_lt bound] at bits
    rw [stride] at bits
    simpa only [decide_eq_decide] using bits
  have lo : 0<(m:ℤ)+v-r := by omega
  have hi : (m:ℤ)+v-r<(m:ℤ)*2 := by omega
  have intx : (v:ℤ)+(m:ℤ)*2*q=x := by exact_mod_cast vx
  have expr : u+(x:ℤ)-r=((m:ℤ)*2)*(k+q)+((m:ℤ)+v-r) := by rw [uh,←intx];ring
  rw [eg,expr,dvd_add_right (dvd_mul_right _ _)]
  intro hd
  exact hi.not_ge (Int.le_of_dvd lo hd)

theorem address_cross (s:Symbols B groups) (h:Printed L s) (small:d<a) (t:Word (a+1)) (atLevel:Active d t)
    (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (r:Tile d) (hg:src s p r≠g) :
    ¬(2:ℤ)^(d+1)∣gap t (anchor L small p g i r) := by
  have hb:=(cross_of_other L s h p g i r hg).2
  have e:=anchor_gap L small p g i r
  have expr : gap t (anchor L small p g i r)=node (origin a) t+(G.rowSlot p (L.rowAt p ⟨g,i⟩)).val-r.val := by
    unfold node gap at e ⊢
    omega
  rw [expr]
  exact residue_cross _ _ r.isLt hb _ atLevel

#print axioms count
#print axioms address_cross

end Paper7.ModeLabels
