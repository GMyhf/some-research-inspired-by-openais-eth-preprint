import Paper7.OrdinaryMenuDiagonalReturn
import Paper7.NativeLocalDeformationMap

/-! The projection is applied to the completed numerical probe in its
actual working ring. It can precede the zero-mode calculation in the
smaller ring, including at a nonzero prescribed probe. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open NativeNetwork NativePackets NativeCauchy NativeLocalDeformation NativeTiles
  ModeLabels SelectedRows SelectedPacket NativePacketSum ZeroMode
open SourceSeats ExposureSeats ExposedOrdinary MeshRatio
open scoped Classical BigOperators

variable {a B d r : ℕ} {R S : Type} [CommRing R] [CommRing S] {N : Net R}
  (F : Packing N a B) (O : Ownership F d r) (φ : TruncatedProbeMenu.Base →+* R) (ψ : R →+* S)
private def reducedOwners : Ownership (mapped F ψ) d r :=
  ⟨O.tiles,O.rg,O.cg,O.row_in,O.col_in⟩
variable (s : Symbols B r) (ha : d<a) (t : FinitePrecision.Word (a+1)) (z : R)
include φ in
private theorem map_return (n : ℕ) (g : Fin r) :
    ψ (contraction (SelectedRecurrence.childNet s ha t z F O (empty s d n) g)) =
      contraction (SelectedRecurrence.childNet s ha t (ψ z) (mapped F ψ) (reducedOwners F O ψ)
        (empty s d n) g) := by
  rw [SelectedRecurrence.child_value, SelectedRecurrence.child_value,
    NormalBarrier.ExposedSupport.map_value O.tiles s ha t z φ ψ]
  unfold value
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg₂ (·*·) _ rfl
  simp only [inherited,retainedRow,retainedCol,map_mul,map_prod]
  rfl

include φ in
private theorem projected_zero_mode (n : ℕ) (nilpotent : (2:S)^(n+1)=0)
    (label : Printed O.tiles s) (live : Active d t)
    (removed : NoCross (n:=n) (mapped F ψ) (reducedOwners F O ψ) s ha t (ψ z)) :
    ψ (deformation F.P (leftValue F) (rightValue F) (weights F.P t z)) =
      ∏g,ψ (contraction (SelectedRecurrence.childNet s ha t z F O (empty s d n) g)) := by
  have measured : ψ (deformation F.P (leftValue F) (rightValue F) (weights F.P t z)) =
      deformation (mapped F ψ).P (leftValue (mapped F ψ)) (rightValue (mapped F ψ))
        (weights (mapped F ψ).P t (ψ z)) := by
    change ψ (deformation F.P _ _ _) = deformation F.P _ _ _
    rw [NativeDeformation.deformation_map]
    simp only [Function.comp_def, MenuRows.map_weight t z φ ψ]
    rw [←funext (mapped_left F ψ),←funext (mapped_right F ψ)]
    rfl
  rw [measured, ZeroMode.complete (n:=n) (mapped F ψ) (reducedOwners F O ψ) s ha t (ψ z)
    (ψ.comp φ) nilpotent label live removed]
  exact Finset.prod_congr rfl (fun g _=>(map_return F O φ ψ s ha t z n g).symm)

variable {k q : ℕ} {E V : Type} [Fintype E] [Fintype V]
  (own : E × Bool → V) (l : V → SourceSeats.Word (k+2) r) (c : E → SourceSeats.Word (k+2) r)
  (fit : ∀ u v, SourceFilling.adjust (SourceHost.oldLoad own l c u v) ≤ height (k+2) (baseCopies k q))
  (word : SourceSeats.Word (k+2) r) (slots : E ↪ Segment k r (2*baseCopies k q))
  (diagonal : ∀ e, cell (seat (slots e) 0)=(word,word)) (T : OrdinaryMenu.Tensors own R)
local notation "Back" => samePack own l c fit word slots diagonal T
local notation "Owners" => sameGroups own l c fit word slots diagonal T 0
local notation "positive" => origin (k+2)+1

include φ in
theorem prescribed_parity (two : (2:S)=0) (z : R) :
    ψ (deformation (Back).P (leftValue Back) (rightValue Back) (weights (Back).P positive z)) =
      ψ (contraction (SourceHost.subdivide own T)) := by
  have ha : 0<k+2 := by omega
  have live : Active 0 positive := ⟨0,by rw [plus_node ha];norm_num⟩
  let G:=mapped Back ψ
  let groups:=reducedOwners Back Owners ψ
  rw [projected_zero_mode Back Owners φ ψ (symbols 0) ha positive z 0 (by simpa using two)
    (printed 0) live (parity_cross G groups _ ha positive (ψ z) two (printed 0) live)]
  calc
    _ = ∏g:Fin r, if g=word 0 then ψ (contraction (SourceHost.subdivide own T)) else 1 :=
      Finset.prod_congr rfl (fun g _=>working_parity (n:=0) own l c fit word slots diagonal T φ ψ two z g)
    _ = _ := by classical simp

include φ in
theorem prescribed_window (window : (2:S)^((k+2)+1)=0) :
    ψ (deformation (Back).P (leftValue Back) (rightValue Back) (weights (Back).P positive 0)) =
      ψ (contraction (SourceHost.subdivide own T)) := by
  have ha : 0<k+2 := by omega
  have live : Active 0 positive := ⟨0,by rw [plus_node ha];norm_num⟩
  have removed : NoCross (n:=k+2) (mapped Back ψ) (reducedOwners Back Owners ψ)
      (symbols 0) ha positive (ψ 0) := by
    rw [map_zero]
    exact fun p g i v=>crossing_zero (Owners).tiles _ (printed 0) ha positive live p g i v
  rw [projected_zero_mode Back Owners φ ψ (symbols 0) ha positive 0 (k+2) window
    (printed 0) live removed]
  calc
    _ = ∏g:Fin r, if g=word 0 then ψ (contraction (SourceHost.subdivide own T)) else 1 :=
      Finset.prod_congr rfl (fun g _=>working_window (n:=k+2) own l c fit word slots diagonal T φ ψ window g)
    _ = _ := by classical simp

end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.prescribed_parity
#print axioms Paper7.OrdinaryMenuDiagonal.prescribed_window
