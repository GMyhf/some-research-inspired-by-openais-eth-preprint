import Paper7.DNNFExplicitNativeBaselineLabels
import Paper7.DNNFExplicitNativeMarkerUnits
import Paper7.DNNFExplicitNativeMass

/-! A canonical ordinary baseline on the original literal subdivision.
Its true prefix-paired pads and densely indexed marker batches fill
one host independently of every later numerical query. -/
noncomputable section
namespace Paper7.DNNF.Explicit.CanonicalHost
open NativeLayout SourceSeats ExposureSeats NativeNetwork NativePackets MarkerBatch MarkerHost ModeLabels
attribute [local instance] Classical.propDecidable
variable (N:ℕ) [NeZero N]
abbrev a:=NativeLayout.short N+2
abbrev h:=NativeLayout.batches N
abbrev regular:=Fin (pads N)
abbrev marker:=Units (MarkedSeats.blocks (a N) 64 (h N)) (a N)
variable (R:Type) [CommRing R] (z:Variable N→Bool)
abbrev baseline:=SourceHost.disjoint (SourceHost.subdivide (NativeLayout.owner N) (tensors N R z)) (SourceHost.forced R (regular N))
abbrev host:=MarkerHost.host (baseline N R z) (MarkedSeats.blocks (a N) 64 (h N)) (a N)
def left:(baseline N R z).V→Word (a N) 64:=Sum.elim (NativeLayout.rowWords N) (fun p=>(cell (seats N (.inr p))).1)
def right:(baseline N R z).W→Word (a N) 64:=Sum.elim (NativeLayout.colWords N) (fun p=>(cell (seats N (.inr (p,false)))).2)
abbrev base:Seat (a N) 64 (half N)≃(baseline N R z).E:=(seats N).symm

theorem labels (s:Seat (a N) 64 (half N)):
    (left N R z ((baseline N R z).left (base N R z s)),right N R z ((baseline N R z).right (base N R z s)))=cell s:=by
  obtain ⟨w,rfl⟩:=(seats N).surjective s
  have at_:(base N R z) (seats N w)=w:=(seats N).symm_apply_apply w
  rw [at_]
  rcases w with ⟨e,b⟩|⟨p,b⟩
  · exact (old_classes N e b).symm
  · cases b
    · rfl
    · exact Prod.ext rfl (pad_classes N p)

abbrev split:=NativeMarker.split (a N) (h N) (show 0<a N by unfold a;omega)
abbrev hidden:=MarkedSeats.packed (split N) (baseline N R z) (base N R z)
abbrev groups (d:Fin (a N)):=MarkedSeats.ownership (split N) (baseline N R z) (base N R z)
  (left N R z) (right N R z) (labels N R z) d

theorem root:contraction (host N R z)=if (graph N).pos (z ∘ PinnedFile.name N) then 1 else 0:=by
  rw [host,MarkerHost.host_count,baseline,SourceHost.padded_value];exact NativeLayout.root N R z

end Paper7.DNNF.Explicit.CanonicalHost
#print axioms Paper7.DNNF.Explicit.CanonicalHost.labels
