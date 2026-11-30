import Paper7.DNNFExplicitNativeAllocation
import Paper7.DNNFExplicitNativePins
import Paper7.FinitePrecisionTwoMenus

/-! One fixed signed padding and one original pin occurrence array.
The hiding and the reflected positive child are actual packet layouts
on the identically typed host. Only the old unit row reads a private bit. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open SourceSeats ExposureSeats NativeNetwork NativePackets NativeCauchy ModeLabels
open OrdinaryMenu SelectedRows
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 8192
variable (N:ℕ) [NeZero N] (R:Type) [CommRing R] (z:Variable N→Bool)

noncomputable abbrev padded:=OrdinaryMenu.graph (h:=batches N) (owner N) (rowWords N) (colWords N) (tensors N R z)
noncomputable abbrev maskedPack:=OrdinaryMenu.layout (owner N) (rowWords N) (colWords N) (tensors N R z)
  (show 0<short N+2 by omega) (fit N)
noncomputable abbrev hiddenGroups (d:Fin (short N+2)):=OrdinaryMenu.owners (owner N) (rowWords N) (colWords N)
  (tensors N R z) (show 0<short N+2 by omega) (fit N) d
noncomputable abbrev reflecting:=samePack (owner N) (rowWords N) (colWords N) (tensors N R z)
  (fit N) (place N) (core N)
noncomputable abbrev reflectedGroups (d:Fin (short N+2)):=sameGroups (owner N) (rowWords N) (colWords N)
  (tensors N R z) (fit N) (place N) (core N) (rowWords N) (colWords N) (placed N) d

theorem padded_root:contraction (padded N R z)=if (graph N).pos (z ∘ PinnedFile.name N) then 1 else 0:=by
  rw [OrdinaryMenu.original_count];exact root N R z

theorem first_divisor {depth:ℕ} (d:Fin (short N+2)) (t:FinitePrecision.Word (short N+2+1)) (ζ:R)
    (φ:TruncatedProbeMenu.Base→+*R) (active:Active d.val t)
    (β:Address (symbols (r:=64) (b:=pages N) d) d.val depth) (g:Fin 64):
    (2:R)^(NativePackets.wires (maskedPack N R z).P/(16*64))∣contraction (SelectedRecurrence.childNet
      (symbols d) d.isLt t ζ (maskedPack N R z) (hiddenGroups N R z d) β g):=
  OrdinaryMenu.first_level (owner N) (rowWords N) (colWords N) (tensors N R z) (show 0<short N+2 by omega) (fit N)
    d t ζ φ active β g

theorem positive_window (depth:ℕ) (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^(short N+2+1)=0):
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<short N+2 by omega) (origin (short N+2)+1) 0
      (reflecting N R z) (reflectedGroups N R z 0) (ZeroMode.empty _ 0 depth) 0)=
        (if (graph N).pos (z ∘ PinnedFile.name N) then 1 else 0):=by
  have q:=same_host_window (n:=depth) (owner N) (rowWords N) (colWords N) (tensors N R z)
    (fit N) (place N) (core N) (rowWords N) (colWords N) (placed N) 0 (rows_zero N) φ hp 0
  rw [if_pos rfl] at q;exact q.trans (root N R z)

omit [CommRing R] in
theorem word_kills (p:ℕ):(2:FinitePrecision.Word p)^p=0:=by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^p)

theorem original_word (depth:ℕ):
    let W:=FinitePrecision.Word (short N+2+1)
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<short N+2 by omega) (origin (short N+2)+1) 0
      (reflecting N W z) (reflectedGroups N W z 0) (ZeroMode.empty _ 0 depth) 0)=
        (PinnedCNF.modelCount (PinnedFile.ordinary N z):W):=by
  dsimp only
  rw [positive_window N _ z depth (TruncatedProbeMenu.reduce _) (word_kills _),PinnedFile.count]
  split <;>simp

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.first_divisor
#print axioms Paper7.DNNF.Explicit.NativeLayout.original_word
