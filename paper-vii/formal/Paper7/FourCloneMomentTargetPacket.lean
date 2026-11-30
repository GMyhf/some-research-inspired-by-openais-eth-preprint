import Paper7.FourCloneMomentOneChoice
import Paper7.FourCloneMomentTargetSlope

/-! Expand a real target packet at its one nonzero mode. Every
other packet/group receives exactly its prescribed zero allocation;
a source factor is introduced only in the selected source group. -/
noncomputable section
namespace Paper7.FourCloneMoment.Mode
open FinitePrecision NativeCauchy NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket
open scoped Classical BigOperators
variable {R:Type} [CommRing R] {a B d r n:ℕ} {P:Layout a B} (L:TileMap P d r) (s:Symbols B r) (live:d<a)
  (t:Word (a+1)) (z:R) (k:Fin B) (u:Tile d) (b:Fin n) (apart:src s k u≠dst s k u)
def ordinaryLeg (p:Fin B) (g:Fin r) (x:PBits L p g) (i:Fin (L.rows p g)):R:=
  if x.1 i then localVal L s t z p g i x.2 else 1-localVal L s t z p g i x.2
def raisedLeg (p:Fin B) (g:Fin r) (x:PBits L p g) (i:Fin (L.rows p g)) (v:Target s p g d n):R:=
  if x.1 i then targetCoeff L s live t z p g i v else -targetCoeff L s live t z p g i v
theorem no_measure (p:Fin B) (g:Fin r) (x:PBits L p g) (off:g≠src s k u):
    sourcePowers (R:=R) L s (singleton s k u b) p g x=1:=by
  unfold sourcePowers;apply Finset.prod_eq_one;intro h _;apply Finset.prod_eq_one;intro v _
  by_cases belongs:src s p v.1.val=g
  · rw [if_pos belongs];have none:¬(p=k ∧ v.1.val=u ∧ v.2=b):=by
      rintro ⟨rfl,at_,_⟩;apply off;rw [←belongs,at_]
    simp [singleton,none]
  · rw [if_neg belongs]
theorem plain (p:Fin B) (g:Fin r) (x:PBits L p g) (unused:p≠k ∨ g≠dst s k u) (off:g≠src s k u):
    entry L s live t z (singleton s k u b) p g x=rows L s t z p g x:=by
  rw [entry,different_target s _ _ _ _ _ unused,constant_rows,no_measure L s k u b p g x off,mul_one]
theorem real_target (x:PBits L k (dst s k u)):
    let g:=dst s k u;let v:=designated s k u b apart
    entry L s live t z (singleton s k u b) k g x=
      ∑i,raisedLeg L s live t z k g x i v*∏j∈Finset.univ.erase i,ordinaryLeg L s t z k g x j:=by
  dsimp only
  rw [←computed_entry];unfold computed
  rw [no_measure L s k u b k (dst s k u) x apart.symm,mul_one,at_target s k u b apart,OneChoice.coefficient]
  rfl
end Paper7.FourCloneMoment.Mode
#print axioms Paper7.FourCloneMoment.Mode.real_target
