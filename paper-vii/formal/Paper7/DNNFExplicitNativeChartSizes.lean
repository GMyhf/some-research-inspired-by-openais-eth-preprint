import Paper7.DNNFExplicitNativeCanonicalNames
import Paper7.PermissionBareTurnWord

/-! The full slot width and all three dimensions of a marker block
are determined by the measured bucket count and capacity. Both
auxiliary numbering systems have exactly the same explicit range. -/
namespace Paper7.DNNF.Explicit.CanonicalHost
open NativeLayout PermissionBareWholeSlots
open SourceSeats (Cell Copies Slot Seat)

def W (N:ℕ):=4096*buckets N
def T (N:ℕ):=2^a N
def S (N:ℕ):=W N*W N*NativeLayout.capacity N

theorem width_at (N:ℕ):64^a N=W N:=full_count (short N)
theorem slot_sixth (N:ℕ):(T N)^6=W N:=by
  rw [←width_at,T,←pow_mul,Nat.mul_comm,pow_mul];rfl

theorem cap_cubic (N:ℕ):NativeLayout.capacity N=h N*(T N)^3:=by
  let k:=short N
  change (2*(h N*2^(2*(k+2)-1)))*4*2^k=h N*(2^(k+2))^3
  rw [show 2*(k+2)-1=k+k+3 by omega,pow_add,pow_add,pow_add]
  ring

theorem header_fields (N:ℕ) (x g:ℕ):
    x^6=W N ∧ g*x^3=NativeLayout.capacity N ↔ x=T N ∧ g=h N:=by
  constructor
  · rintro ⟨pow_,mult⟩
    have id:x=T N:=Nat.pow_left_injective (by decide:6≠0) (pow_.trans (slot_sixth N).symm)
    subst x;rw [cap_cubic] at mult
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.two_pow_pos _)) mult⟩
  · rintro ⟨rfl,rfl⟩;exact ⟨slot_sixth N,(cap_cubic N).symm⟩

theorem array_single (N:ℕ):arraySize (buckets N) (NativeLayout.capacity N)=S N:=by unfold arraySize PermissionBareWholeSlots.span S W;ring
theorem array_double (N:ℕ):arraySize (buckets N) (NativeLayout.capacity N+NativeLayout.capacity N)=2*S N:=by unfold arraySize PermissionBareWholeSlots.span S W;ring
theorem segs (N:ℕ):segCount N=S N:=by change width_ _*width_ _*_=W N*W N*_;rw [full_count];rfl

variable (N:ℕ) [NeZero N]
theorem regular_count:pads N=S N-wires N:=by
  have c:=capacity_ (NativeLayout.capacity N) (wires N) (NativeLayout.capacity N+NativeLayout.capacity N) (endpointPair N) (Nat.le_add_right ..) (fitsOld N)
  replace c:=c.trans (array_double N)
  change holeNum N+2*wires N=2*S N at c
  change holeNum N/2=_;omega

theorem free_count:freeCount N=S N-2*wires N:=by
  have c:=capacity_ (NativeLayout.capacity N) (wires N) (NativeLayout.capacity N) (endpointPair N) le_rfl (fitsOld N)
  have eq:segCount N=arraySize (buckets N) (NativeLayout.capacity N):=(segs N).trans (array_single N).symm
  change PermissionExposedCompactRank.rank (freeFlags N) (segCount N)=_
  rw [eq];change holeCount (NativeLayout.capacity N) (wires N) (NativeLayout.capacity N) (endpointPair N)=_
  replace c:=c.trans (array_single N);omega

omit [NeZero N] in
theorem marker_count:NativeMarker.componentSize (a N) (h N)=S N:=by
  unfold NativeMarker.componentSize NativeMarker.blockSize S
  rw [width_at,cap_cubic];change ((_*_*_*T N)*T N)*T N=_;ring

theorem common_count:nHidden N=2*S N-wires N:=by
  have c:=capacity_ (NativeLayout.capacity N) (wires N) (NativeLayout.capacity N) (endpointPair N) le_rfl (fitsOld N)
  replace c:=c.trans (array_single N)
  rw [nHidden,regular_count,marker_count];omega

omit [NeZero N] in
theorem records:4*S N=PermissionUniversalSchedule.mass (layer N):=by
  rw [←physical_size];change 4*(W N*W N*NativeLayout.capacity N)=Fintype.card ((Cell (a N) 64 × Copies (NativeLayout.pages N))×Slot (a N))
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←width_at]
  change 4*(64^a N*64^a N*(NativeLayout.pages N*4*2^(short N)))=64^a N*64^a N*(NativeLayout.pages N*4)*2^(short N+2)
  rw [pow_add];ring

end Paper7.DNNF.Explicit.CanonicalHost
#print axioms Paper7.DNNF.Explicit.CanonicalHost.header_fields
#print axioms Paper7.DNNF.Explicit.CanonicalHost.records
