import Paper7.FourCloneMomentMapEntry
import Paper7.FourCloneMomentReadLift

/-! A scalar map on the very same four-clone CNF preserves every
original literal and incidence, retaining all geometry and all
group/packet addresses of the completed child product. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork NativePackets NativeTiles SelectedRows NativeCauchy SelectedPacket ModeLabels
  FinitePrecision NativePacketSum TrivSqZeroExt
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  {A S:Type} [CommRing A] [CommRing S] (σ:V→Bool) {a B d r n:ℕ}
  (F:Packing (network G reg A σ) a B) (O:Ownership F d r)
def inRing (S:Type) [CommRing S]:Packing (network G reg S σ) a B:=⟨F.P,F.M,F.rowWire,F.colWire,F.aligns⟩
def inChart (S:Type) [CommRing S]:Ownership (inRing G reg σ F S) d r:=⟨O.tiles,O.rg,O.cg,O.row_in,O.col_in⟩
theorem numeral_map (φ:A→+*S) (b:Bool):φ (numeral b)=numeral b:=by cases b <;>simp [numeral]
theorem old_map (φ:A→+*S) (g:Fin r) (x:Bits O.tiles g):
    φ (inherited O.tiles (retainedRow F O) (retainedCol F O) g x)=
      inherited O.tiles (retainedRow (inRing G reg σ F S) (inChart G reg σ F O S)) (retainedCol (inRing G reg σ F S) (inChart G reg σ F O S)) g x:=by
  simp only [inherited,retainedRow,retainedCol,map_mul,map_prod]
  apply congrArg₂ (·*·) <;> apply Finset.prod_congr rfl <;>intro v _ <;>exact numeral_map φ _
variable (s:Symbols B r) (sm:d<a) (t:Word (a+1)) (β:Address s d n)
theorem changed (φ:A→+*S) (z:A) (w:S) (entry_:∀p g x,φ (entry O.tiles s sm t z β p g x)=entry O.tiles s sm t w β p g x):
    φ (∏g,contraction (SelectedRecurrence.childNet s sm t z F O β g))=
      ∏g,contraction (SelectedRecurrence.childNet s sm t w (inRing G reg σ F S) (inChart G reg σ F O S) β g):=by
  rw [map_prod];apply Finset.prod_congr rfl;intro g _
  simp_rw [SelectedRecurrence.child_value,value,map_sum]
  apply Finset.sum_congr rfl;intro x _;rw [map_mul,map_prod,old_map]
  apply congrArg₂ (·*·) rfl;exact Finset.prod_congr rfl (fun p _=>entry_ p g _)
theorem equal_images (φ:A→+*S) (w:S):
    (∏g,contraction (SelectedRecurrence.childNet s sm t w (ProbeMaps.packing F φ) (ProbeMaps.owns F O φ) β g))=
      ∏g,contraction (SelectedRecurrence.childNet s sm t w (inRing G reg σ F S) (inChart G reg σ F O S) β g):=by
  apply Finset.prod_congr rfl;intro g _
  simp only [SelectedRecurrence.child_value,value];apply Finset.sum_congr rfl;intro x _
  apply congrArg₂ (·*·) _ rfl
  simp only [inherited,retainedRow,retainedCol];apply congrArg₂ (·*·) <;> apply Finset.prod_congr rfl <;> intro v _ <;> exact numeral_map φ _
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.changed
#print axioms Paper7.FourCloneMoment.CNF.equal_images
