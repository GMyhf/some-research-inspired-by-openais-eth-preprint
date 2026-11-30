import Paper7.OrdinaryMenuCertifiedRename
import Paper7.NormalBarrierExposedReduction
import Paper7.AlgebraNativePublicTerminal
import Paper7.AlgebraNativeWordCoordinates

/-! The empty exponent tuple is an actual feasible posted menu address.
Its finite canonical word agrees with the numerical integral zero-mode
group contraction. The equality persists at every available lower width. -/
noncomputable section
namespace Paper7.NativeShadow.Frozen
open NativeNetwork NativePackets NativePacketSum NativeTiles NativeMesh ModeLabels SelectedRows SelectedPacket
open scoped Classical BigOperators
variable {A S L:Type} [CommRing A] [CommRing S] [CommRing L] [Algebra ℚ L] {N:Net A}
  (G:Frozen S N)
def zeroChoice (p:ℕ) (t:G.Point):G.Choice p t:=
  ⟨fun _=>⟨0,by simp⟩,by
    constructor
    · simp [totalDegreeOf]
    · simp [SelectedRecurrence.weight,localWeight,ModeChoices.weight,fromPick]⟩
omit [CommRing A] in
theorem zero_modes (p:ℕ) (t:G.Point):
    fromPick (G.symbols t) (G.zeroChoice p t).val=ZeroMode.empty (G.symbols t) (G.depth t) (G.index p t):=rfl
variable (D:NativeShadow.Order S A L)
abbrev integralZero (p:ℕ) (t:G.Point) (j:G.Probe) (g:Fin 64):A:=contraction
  (SelectedRecurrence.childNet (G.symbols t) (G.depth_lt t) t.val (D.coeff (G.probes t j)) G.F (G.views t)
    (ZeroMode.empty (G.symbols t) (G.depth t) (G.index p t)) g)
theorem actual_zero (p:ℕ) (t:G.Point) (j:G.Probe) (g:Fin 64):
    NativeWords.reduce A (G.index p t+1) (contraction (G.child D p t j (G.zeroChoice p t) g))=
      NativeWords.reduce A (G.index p t+1) (G.integralZero D p t j g):=by
  rw [G.child_reduce,G.zero_modes,integralZero,SelectedRecurrence.child_value]
  let ρ:=NativeWords.reduce A (G.index p t+1)
  have mapped:=NormalBarrier.ExposedSupport.map_value (d:=G.depth t) (n:=G.index p t)
    (G.views t).tiles (G.symbols t) (G.depth_lt t) t.val (D.coeff (G.probes t j)) (D.coeff.comp D.base) ρ
    (inherited (G.views t).tiles (retainedRow G.F (G.views t)) (retainedCol G.F (G.views t))) g
  apply Eq.trans _ mapped.symm
  apply congrArg (fun old=>SelectedPacket.value (G.views t).tiles (G.symbols t) (G.depth_lt t) t.val
    (ρ (D.coeff (G.probes t j))) old (ZeroMode.empty (G.symbols t) (G.depth t) (G.index p t)) g)
  funext k x
  exact (map_mul ρ _ _).symm

variable [Algebra TruncatedProbeMenu.Base A] {I:Type} [Fintype I] (basis:Module.Basis I TruncatedProbeMenu.Base A)
theorem canonical_zero (p:ℕ) (t:G.Point) (j:G.Probe) (g:Fin 64) (h:ℕ) (within:h≤G.index p t+1):
    NativeFinite.down (A:=A) within
      (NativeWords.reduce A (G.index p t+1) (NativePublicTerminal.lift D G basis p t j (G.zeroChoice p t) g))=
      NativeWords.reduce A h (G.integralZero D p t j g):=by
  rw [NativePublicTerminal.lift_word,G.actual_zero,NativeFinite.down_reduce]
end Paper7.NativeShadow.Frozen
#print axioms Paper7.NativeShadow.Frozen.zeroChoice
#print axioms Paper7.NativeShadow.Frozen.actual_zero
#print axioms Paper7.NativeShadow.Frozen.canonical_zero
