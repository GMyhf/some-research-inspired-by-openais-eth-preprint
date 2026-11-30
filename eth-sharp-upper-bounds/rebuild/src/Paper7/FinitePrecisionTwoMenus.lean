import Paper7.FinitePrecisionSameHostMenu
import Paper7.FinitePrecisionOnlyZero

/-! The completed probe on the actual literally shared signed host,
including all nonzero-mode terms, and parity at every available ζ. -/

namespace Paper7.ExposureSeats

open NativeNetwork NativePackets NativeCauchy ModeLabels SourceSeats ExposedOrdinary MeshRatio Finset
attribute [local instance] Classical.propDecidable
open scoped BigOperators

variable {k r q n:ℕ} {E V R:Type} [Fintype E] [Fintype V] [CommRing R]
  (own:E×Bool→V) (oldL:V→Word (k+2) r) (oldC:E→Word (k+2) r) (T:OrdinaryMenu.Tensors own R)
  (fit:∀u v,SourceFilling.adjust (SourceHost.oldLoad own oldL oldC u v)≤height (k+2) (baseCopies k q))
  (slots:E×Bool ↪ Segment k r (2*baseCopies k q)) (good:∀e,Core (cell (seat (slots e) 0)))
  (l:V→Word (k+2) r) (c:E→Word (k+2) r) (classes:∀e,cell (seat (slots e) 0)=originalClass own l c e)
  (g₀:Fin r) (core:∀v,l v 0=g₀)

include core in
theorem same_host_parity (two:(2:R)=0) (z:R) (g:Fin r) :
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (origin (k+2)+1) z
      (samePack own oldL oldC T fit slots good) (sameGroups own oldL oldC T fit slots good l c classes 0)
      (ZeroMode.empty _ 0 n) g)=if g=g₀ then contraction (SourceHost.subdivide own T) else 1 := by
  rw [NativeRename.returns]
  exact exposed_successor_parity own l c slots good classes T _ g₀ core two z g

section
local notation "F" => samePack own oldL oldC T fit slots good
local notation "O" => sameGroups own oldL oldC T fit slots good l c classes 0
local notation "t" => origin (k+2)+1

include core classes in
theorem full_window (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^((k+2)+1)=0) :
    deformation (F).P (leftValue F) (rightValue F) (weights (F).P t 0)=contraction (SourceHost.subdivide own T) := by
  have ha:0<k+2:=by omega
  have ac:Active 0 t:=⟨0,by rw [plus_node ha];norm_num⟩
  rw [ZeroMode.complete (n:=k+2) F O (symbols 0) ha t 0 φ hp (printed 0) ac
    (fun p g i v=>crossing_zero (O).tiles _ (printed 0) ha t ac p g i v)]
  calc
    _=∏g:Fin r,if g=g₀ then contraction (SourceHost.subdivide own T) else 1 :=
      prod_congr rfl (fun g _=>same_host_window (n:=k+2) own oldL oldC T fit slots good l c classes g₀ core φ hp g)
    _=_:=by classical simp

include core classes in
theorem full_parity (φ:TruncatedProbeMenu.Base→+*R) (two:(2:R)=0) (z:R) :
    deformation (F).P (leftValue F) (rightValue F) (weights (F).P t z)=contraction (SourceHost.subdivide own T) := by
  have ha:0<k+2:=by omega
  have ac:Active 0 t:=⟨0,by rw [plus_node ha];norm_num⟩
  rw [ZeroMode.complete (n:=0) F O (symbols 0) ha t z φ (by simpa using two) (printed 0) ac
    (ZeroMode.parity_cross F O _ ha t z two (printed 0) ac)]
  calc
    _=∏g:Fin r,if g=g₀ then contraction (SourceHost.subdivide own T) else 1 :=
      prod_congr rfl (fun g _=>same_host_parity (n:=0) own oldL oldC T fit slots good l c classes g₀ core two z g)
    _=_:=by classical simp

end

#print axioms same_host_parity
#print axioms full_window
#print axioms full_parity

end Paper7.ExposureSeats
