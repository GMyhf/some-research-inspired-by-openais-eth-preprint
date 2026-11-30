import Paper7.NormalBarrierExposedReduction

/-! A homomorphism out of the full native working ring commutes with
the actual reflected zero-mode return. The target alone must satisfy
its specified a+1-bit precision. -/

noncomputable section
namespace Paper7.NormalBarrier.ExposedSupport
open NativeCauchy NativePackets NativeNetwork SourceSeats ExposureSeats MeshRatio ModeLabels ExposedOrdinary SourceHost
attribute [local instance] Classical.propDecidable
variable {k r b n:ℕ} {E V R S:Type} [Fintype E] [Fintype V] [CommRing R] [CommRing S]
  (own:E×Bool→V) (l:V→SourceSeats.Word (k+2) r) (c:E→SourceSeats.Word (k+2) r)
  (slots:E×Bool ↪ Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (classes:∀e,cell (seat (slots e) 0)=originalClass own l c e)
  (T:OrdinaryMenu.Tensors own R) (pol:Units slots→Bool) (g₀:Fin r) (core:∀v,l v 0=g₀)

abbrev physical (g:Fin r) := child (n:=n) (symbols 0) (show 0<k+2 by omega) (origin (k+2)+1) 0
  (backPack own slots good T pol) (backGroups own l c slots good classes T pol 0) g

include core in
theorem return_window (ψ:R→+*S) (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:S)^((k+2)+1)=0) (g:Fin r) :
    ψ (contraction (physical (n:=n) own l c slots good classes T pol g))=
      if g=g₀ then ψ (contraction (subdivide own T)) else 1 := by
  have ha:0<k+2:=by omega
  have ac:Active 0 (origin (k+2)+1):=⟨0,by rw [plus_node ha]; norm_num⟩
  let F:=backPack own slots good T pol
  let P:=backPlan own l c slots good classes T pol g₀ core
  have routing : ZeroMode.Routing (weights F.P (origin (k+2)+1) (ψ (0:R))) (origin (k+2)+1) := by
    intro p i j
    rw [map_zero,plus_matrix (ψ.comp φ) ha hp,plus_node ha]
    by_cases h:(F.P.colSlot p j).val=(F.P.rowSlot p i).val+1
    · rw [if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]
  exact map_hard_root (symbols 0) (by omega) (origin (k+2)+1) 0 φ ψ own T pol _ _ (printed 0) ac P routing g

end Paper7.NormalBarrier.ExposedSupport

#print axioms Paper7.NormalBarrier.ExposedSupport.return_window
