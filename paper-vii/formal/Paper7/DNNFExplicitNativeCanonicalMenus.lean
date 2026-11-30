import Paper7.DNNFExplicitNativeCanonicalNames
import Paper7.DNNFExplicitNativeSurvivors

/-! Both canonical numberings act on the same marked graph, with the
actual computed auxiliary permutation. All later menus use that single
host and split; the reflected positive child retains all low digits. -/
noncomputable section
set_option maxHeartbeats 850000
namespace Paper7.DNNF.Explicit.CanonicalHost
open NativeLayout SourceSeats ExposureSeats NativeNetwork NativePackets ModeLabels SelectedRows
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 8192
variable (N:ℕ) [NeZero N] (R:Type) [CommRing R] (z:Variable N→Bool)

abbrev rename_:=NativeRename.sameSigns (shared N) (SourceHost.subdivide (NativeLayout.owner N) (tensors N R z))
  (MarkerHost.polarity (K:=MarkedSeats.blocks (a N) 64 (h N)) (a:=a N))
abbrev positive:=NativeRename.transport (rename_ N R z)
  (backPack (NativeLayout.owner N) (NativeLayout.place N) (core N) (tensors N R z) (signs N))
abbrev posGroups (d:Fin (a N)):=NativeRename.owners (rename_ N R z) _ (backGroups (NativeLayout.owner N)
  (NativeLayout.rowWords N) (NativeLayout.colWords N) (NativeLayout.place N) (core N) (placed N) (tensors N R z) (signs N) d)

theorem hidden_child {depth:ℕ} (d:Fin (a N)) (t:FinitePrecision.Word (a N+1)) (ζ:R)
    (φ:TruncatedProbeMenu.Base→+*R) (active:Active d.val t) (β:Address (symbols (r:=64) (b:=pages N) d) d.val depth) (g:Fin 64):
    (2:R)^(PermissionUniversalSchedule.mass (layer N)/1024)∣contraction
      (SelectedRecurrence.childNet (symbols d) d.isLt t ζ (hidden N R z) (groups N R z d) β g):=by
  have e:=MarkedSeats.linear_return (split N) (baseline N R z) (base N R z) (left N R z) (right N R z) (labels N R z)
    rfl (OrdinaryMenu.marker_balance (a N) (h N) (by unfold a;omega)) d t ζ φ active β g
  have mass:=NativeLayout.packed_wires N R z
  change wires (full (a N) (SourceSeats.pages (a N) 64 (pages N)))=PermissionUniversalSchedule.mass (layer N) at mass
  change (2:R)^(wires (full (a N) (SourceSeats.pages (a N) 64 (pages N)))/(16*64))∣_ at e
  rw [mass] at e;exact e

theorem positive_word (depth:ℕ) (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^(a N+1)=0):
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<a N by unfold a;omega) (origin (a N)+1) 0
      (positive N R z) (posGroups N R z 0) (ZeroMode.empty _ 0 depth) 0)=
        (PinnedCNF.modelCount (PinnedFile.ordinary N z):R):=by
  rw [NativeRename.returns]
  rw [exposed_window (NativeLayout.owner N) (NativeLayout.rowWords N) (NativeLayout.colWords N) (NativeLayout.place N) (core N)
    (placed N) (tensors N R z) (signs N) 0 (rows_zero N) φ hp 0,if_pos rfl,NativeLayout.root,PinnedFile.count]
  split <;>simp

theorem full_marked (d:Fin (a N)) (t:FinitePrecision.Word (a N+1)) (ζ:R)
    (φ:TruncatedProbeMenu.Base→+*R) (active:Active d.val t):
    (2:R)^(PermissionUniversalSchedule.mass (layer N)/16)∣deformation (hidden N R z).P
      (leftValue (hidden N R z)) (rightValue (hidden N R z)) (weights (hidden N R z).P t ζ):=by
  have e:=MarkedSeats.integral_probe (split N) (baseline N R z) (base N R z) (left N R z) (right N R z) (labels N R z)
    rfl (OrdinaryMenu.marker_balance (a N) (h N) (by unfold a;omega)) (by decide:0<64) d t ζ φ active
  have mass:=NativeLayout.packed_wires N R z
  change NativePackets.wires (full (a N) (SourceSeats.pages (a N) 64 (NativeLayout.pages N)))=PermissionUniversalSchedule.mass (layer N) at mass
  change (2:R)^(NativePackets.wires (full (a N) (SourceSeats.pages (a N) 64 (NativeLayout.pages N)))/16)∣_ at e
  rw [mass] at e;exact e

open NormalBarrier.ExposedSupport MeshRatio
def models (n:ℕ) (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*ZMod 2):
    surviving ψ (NormalBarrier.ExposedSupport.child (n:=n) (symbols 0) (show 0<a N by unfold a;omega) (origin (a N)+1) 0
       (positive N R z) (posGroups N R z 0) 0) ≃
       {x:Variable N→Bool // DefinitionalCNF.Holds (PinnedFile.ordinary N z) x}:=by
  let l:=NativeLayout.rowWords N;let c:=NativeLayout.colWords N;let t:=tensors N R z;let o:=NativeLayout.owner N
  let F:=backPack o (NativeLayout.place N) (core N) t (signs N)
  let O:=backGroups o l c (NativeLayout.place N) (core N) (placed N) t (signs N) 0
  let plan:=backPlan o l c (NativeLayout.place N) (core N) (placed N) t (signs N) 0 (rows_zero N)
  have ac:Active 0 (origin (a N)+1):=⟨0,by rw [plus_node (by unfold a;omega)];norm_num⟩
  let q:=renamed (n:=n) (rename_ N R z) F O (symbols 0) (show 0<a N by unfold a;omega) (origin (a N)+1) 0 φ ψ (printed 0) 0
  let p:=exposedAssignments (n:=n) (origin (a N)+1) ψ o t (signs N) F O (symbols 0) (by omega) (printed 0) ac plan 0 φ
  exact q.trans (p.trans (originalModels N z ψ))

end Paper7.DNNF.Explicit.CanonicalHost
#print axioms Paper7.DNNF.Explicit.CanonicalHost.positive_word
