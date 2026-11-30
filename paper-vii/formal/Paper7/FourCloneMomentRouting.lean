import Paper7.FourCloneMomentPartialShift
import Paper7.AlgebraPermissionUniversalVertex

/-! On one real packet the partial shift is injective in both
directions. Transporting the product of matched row weights through
that partial injection yields one local unary at every targeted
old column port, also when either end of a packet is a padding hole. -/
noncomputable section
namespace Paper7.FourCloneMoment.Routing
open FinitePrecision NativePackets NativeTiles SelectedRows ModeLabels ZeroMode MenuRows
open scoped BigOperators
variable {a B d r:ℕ} {G:Layout a B} (L:TileMap G d r) (t:Word (a+1))
theorem col_unique (p:Fin B) (g:Fin r) {i k:Fin (L.rows p g)} (j:Cols L p g)
    (one:Hit L t p g i j) (two:Hit L t p g k j):i=k:=by
  have e:=one.symm.trans two
  have same:G.rowSlot p (L.rowAt p ⟨g,i⟩)=G.rowSlot p (L.rowAt p ⟨g,k⟩):=by apply Fin.ext;omega
  exact eq_of_heq (Sigma.mk.inj_iff.mp ((L.rowAt p).injective (G.row_inj p same))).2

variable {R:Type} [CommRing R]
def unary (c:R) (b:Bool):R:=if b then 1-c else 1
def occurs (p:Fin B) (g:Fin r) (j:Cols L p g):Prop:=∃i,Hit L t p g i j
def multiplier (p:Fin B) (g:Fin r) (j:Cols L p g) (c:R) (b:Bool):R:=by
  classical exact if occurs L t p g j then unary c b else 1
theorem switched (p:Fin B) (g:Fin r) (c:R) (x:Cols L p g→Bool):
    (∏i,unary c (shifted L t p g i x))=∏j:Cols L p g,multiplier L t p g j c (x j):=by
  classical
  let term:=fun i j=>if Hit L t p g i j then unary c (x j) else 1
  have row(i:Fin (L.rows p g)):unary c (shifted L t p g i x)=∏j,term i j:=by
    by_cases yes:∃j,Hit L t p g i j
    · obtain ⟨j,hit⟩:=yes;rw [shifted_hit L t p g i x j hit,Finset.prod_eq_single j]
      · simp [term,hit]
      · intro q _ ne;exact if_neg (fun h=>ne (hit_unique L t p g i h hit))
      · simp
    · rw [shifted_missing L t p g i x (fun j h=>yes ⟨j,h⟩)];symm
      apply Finset.prod_eq_one;intro j _;exact if_neg (fun h=>yes ⟨j,h⟩)
  simp_rw [row];rw [Finset.prod_comm];apply Finset.prod_congr rfl;intro j _
  unfold multiplier occurs
  by_cases yes:∃i,Hit L t p g i j
  · obtain ⟨i,hit⟩:=yes;rw [if_pos ⟨i,hit⟩,Finset.prod_eq_single i]
    · exact if_pos hit
    · intro k _ ne;exact if_neg (fun h=>ne (col_unique L t p g j h hit))
    · simp
  · rw [if_neg yes];apply Finset.prod_eq_one;intro i _;exact if_neg (fun h=>yes ⟨i,h⟩)
end Paper7.FourCloneMoment.Routing
#print axioms Paper7.FourCloneMoment.Routing.switched
