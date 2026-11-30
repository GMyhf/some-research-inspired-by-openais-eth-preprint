import Paper7.DNNFExplicitNativeCapacity
import Paper7.DNNFExplicitNativeOwners

/-! Fixed public row and occurrence numbers determine the original
four-slot reservations. Every port and all padding dimensions depend
on the modulus alone. The resulting target has linear physical mass. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open PermissionExposedFirstFit PermissionUniversalLinearSize SourceSeats ExposureSeats

def layer (N:ℕ):=exp (sites N) (2*wires N)
def span (N:ℕ):=width (sites N) (2*wires N)
def short (N:ℕ):=span N-2
def batches (N:ℕ):=OrdinaryMenu.batches (layer N) (span N)
def half (N:ℕ):=baseCopies (short N) (batches N)
def pages (N:ℕ):=2*half N
def buckets (N:ℕ):=labels (short N)
def capacity (N:ℕ):=reserveCount (short N) (pages N)

theorem meshes (N:ℕ):short N+2=span N:=Nat.sub_add_cancel (powers _ _).1
theorem pages_eq (N:ℕ):pages N=PermissionUniversalSchedule.copies (layer N) (span N):=split_copies _ _
theorem capacity_eq (N:ℕ):capacity N=PermissionExposedAllocationBudget.cap (sites N) (2*wires N):=by
  change pages N*4*2^(short N)=_;rw [pages_eq];rfl
theorem slack (N:ℕ):9*(sites N/labels (short N)+1)+9*(sites N/labels (short N)+1)<
    (reserveCount (short N) (pages N)-1)*labels (short N):=by
  have h:=room_nine (sites N) (2*wires N)
  change 18*(sites N/labels (short N)+1)<(PermissionExposedAllocationBudget.cap (sites N) (2*wires N)-1)*labels (short N) at h
  rw [←capacity_eq] at h;change _<(capacity N-1)*labels (short N);omega

variable (N:ℕ) [NeZero N]
def endpointPair:=ends (q:=labels (short N)) (indexed N)
def rowWords (v:Site N):Word (short N+2) 64:=label (short N) (bucket (siteId N v))
def colWords (w:Wire N):Word (short N+2) 64:=
  label (short N) (color (capacity N) (endpointPair N) (wireId N w).val)
def place:Wire N×Bool↪Segment (short N) 64 (pages N):=
  ((wireId N).prodCongr (Equiv.refl Bool)).toEmbedding.trans
    (PermissionExposedFirstFit.assignment (short N) (pages N) 9 (indexed N) (degree N) (slack N))

theorem placed (p:Wire N×Bool):cell (seat (place N p) 0)=originalClass (owner N) (rowWords N) (colWords N) p:=by
  obtain ⟨w,b⟩:=p
  have h:=assigned (short N) (pages N) 9 (indexed N) (degree N) (slack N) (wireId N w,b)
  change cell (seat (place N (w,b)) 0)=(label (short N) (bucket (siteId N (owner N (w,b)))),_)
  simpa only [indexed,Equiv.symm_apply_apply] using h

omit [NeZero N] in
theorem rows_zero (v:Site N):rowWords N v 0=0:=rfl
theorem core (p:Wire N×Bool):Core (cell (seat (place N p) 0)):=by
  rw [placed];exact fixed_core 0 0 _ _
theorem fit (u v:Word (short N+2) 64):
    SourceFilling.adjust (SourceHost.oldLoad (owner N) (rowWords N) (colWords N) u v)≤height (short N+2) (half N):=
  half_room (owner N) (rowWords N) (colWords N) (place N) (placed N) u v

omit [NeZero N] in
theorem physical_size:Fintype.card (Seat (short N+2) 64 (pages N))=PermissionUniversalSchedule.mass (layer N):=by
  rw [meshes,pages_eq]
  exact PermissionUniversalSchedule.seat_mass _ _ (powers (sites N) (2*wires N)).2.1
omit [NeZero N] in
theorem linear:Fintype.card (Seat (short N+2) 64 (pages N))≤
    3*(2^131072+2*constant)*(24*(N*N)+2):=by
  rw [physical_size];apply ((prices (sites N) (2*wires N)).2.2.2).trans
  apply Nat.mul_le_mul_left
  have h:=Printed.entries_length N
  change N*N+(N*N+(Printed.entries N).length)+2*(N*N+(Printed.entries N).length*2)+2≤_
  omega

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.placed
#print axioms Paper7.DNNF.Explicit.NativeLayout.linear
